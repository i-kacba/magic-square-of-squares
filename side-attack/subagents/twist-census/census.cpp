#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

using Factors = std::array<int, 2>;
struct Offset {
    uint64_t key;
    int value;
    int factor = 0;
    auto operator<=>(const Offset&) const = default;
};
struct Hit {
    int m, a, b;
    unsigned flags;
    std::array<int, 9> parts;
    auto operator<=>(const Hit&) const = default;
};
constexpr unsigned single_twist = 1, two_primes = 2, seven_squares = 4, near_twist = 8;
struct Tables {
    std::vector<int> spf, kernel;
    std::vector<uint8_t> omega;

    explicit Tables(int n) : spf(n + 1), kernel(n + 1), omega(n + 1) {
        kernel[1] = 1;
        for (int p = 2; p <= n; ++p) {
            if (spf[p]) continue;
            for (int x = p; x <= n; x += p) {
                if (!spf[x]) spf[x] = p;
            }
        }
        for (int x = 2; x <= n; ++x) {
            const int p = spf[x], y = x / p;
            if (y % p == 0) {
                kernel[x] = kernel[y / p];
                omega[x] = omega[y / p];
            } else {
                kernel[x] = p * kernel[y];
                omega[x] = 1 + omega[y];
            }
        }
    }

    Factors prime_factors(int d) const {
        const int p = spf[d];
        const int q = d / p;
        return {p, q == 1 ? 0 : q};
    }

    std::array<int, 9> board(int m, int a, int b) const {
        return {kernel[m+a], kernel[m-a-b], kernel[m+b],
                kernel[m-a+b], kernel[m], kernel[m+a-b],
                kernel[m-b], kernel[m+a+b], kernel[m-a]};
    }

    unsigned classify(const std::array<int, 9>& parts) const {
        int squares = 0, top_count = 0;
        Factors all{0, 0};
        bool fits = true;
        for (unsigned i = 0; i < parts.size(); ++i) {
            const int d = parts[i];
            if (d == 1) {
                ++squares;
                continue;
            }
            if (fits) {
                if (omega[d] > 2) {
                    fits = false;
                } else {
                    for (int p : prime_factors(d)) {
                        if (!p || p == all[0] || p == all[1]) continue;
                        if (!all[0]) all[0] = p;
                        else if (!all[1]) all[1] = p;
                        else fits = false;
                    }
                }
            }
            int count = 0;
            for (int e : parts) count += e == d;
            top_count = std::max(top_count, count);
        }
        unsigned flags = fits ? two_primes : 0;
        if (squares >= 7) flags |= seven_squares;
        if (squares + top_count >= 8) flags |= near_twist;
        if (squares + top_count >= 9) flags |= single_twist;
        return flags;
    }
};

size_t group_end(const std::vector<Offset>& offsets, size_t i) {
    size_t j = i + 1;
    while (j < offsets.size() && offsets[j].key == offsets[i].key) ++j;
    return j;
}

template <typename Add>
void equal_or_zero(std::vector<Offset>& offsets, Add add) {
    std::sort(offsets.begin(), offsets.end());
    size_t free_end = 0;
    while (free_end < offsets.size() && offsets[free_end].key == 0) ++free_end;
    for (size_t i = 0; i < free_end; ++i) {
        for (size_t j = i + 1; j < offsets.size(); ++j) add(offsets[i].value, offsets[j].value);
    }
    for (size_t i = free_end; i < offsets.size();) {
        const size_t j = group_end(offsets, i);
        for (size_t u = i; u < j; ++u) {
            for (size_t v = u + 1; v < j; ++v) add(offsets[u].value, offsets[v].value);
        }
        i = j;
    }
}

class Search {
    const Tables& t;
    std::vector<Offset> twists, prime_pairs;
    std::vector<int> square_pairs, divisors, factors;

    void keep(int m, int a, int b, unsigned required) {
        if (a <= 0 || a >= b || 2*a == b || a+b >= m) return;
        const auto parts = t.board(m, a, b);
        const unsigned flags = t.classify(parts);
        if ((flags & required) && std::gcd(m, std::gcd(a, b)) == 1) {
            hits.push_back({m, a, b, flags, parts});
        }
    }

    void factor_center(int m) {
        factors.clear();
        for (int n = 2*m; n > 1;) {
            const int p = t.spf[n];
            factors.push_back(p);
            do n /= p; while (n % p == 0);
        }
    }

    void collect_twists(int m) {
        twists.clear();
        square_pairs.clear();
        for (int r = 1, x = 1; x < 2*m; x += 2*r + 1, ++r) {
            const int y = 2*m-x;
            if (x == y) continue;
            const int d = t.kernel[y];
            if (d == 1) {
                if (x > y) continue;
                square_pairs.push_back(m-x);
                twists.push_back({0, m-x});
            } else {
                twists.push_back({static_cast<uint64_t>(d), std::abs(m-x)});
            }
        }
        divisors.assign(1, 1);
        for (int p : factors) {
            const size_t size = divisors.size();
            for (size_t i = 0; i < size; ++i) {
                const int d = divisors[i] * p;
                if (d < m) divisors.push_back(d);
            }
        }
        // If both opposite entries have part d, then d divides their sum 2*m.
        for (size_t i = 1; i < divisors.size(); ++i) {
            const int d = divisors[i];
            for (int r = 1, x = d; x < m; x += d * (2*r + 1), ++r) {
                if (t.kernel[2*m-x] == d) twists.push_back({static_cast<uint64_t>(d), m-x});
            }
        }
    }

    void collect_one_prime(int m, int p) {
        // For each pair, the extra primes outside {p} must comprise at most one q.
        // If both entries contain q, then q divides 2*m. Otherwise one entry
        // belongs to {1,p}, so enumerate its square multiples directly.
        for (int d : {1, p}) {
            for (int r = 1, x = d; x < 2*m; x += d * (2*r + 1), ++r) {
                const int y = 2*m-x;
                const int sy = t.kernel[y];
                if (x == y || (x > y && (sy == 1 || sy == p))) continue;
                const int extra = sy % p == 0 ? sy / p : sy;
                if (extra == 1 || t.omega[extra] == 1)
                    prime_pairs.push_back({extra == 1 ? 0u : unsigned(extra), std::abs(m-x)});
            }
        }
        for (int q : factors) {
            if (q == p) continue;
            for (int64_t part : {int64_t(q), int64_t(p)*q}) {
                if (part >= m) continue;
                const int d = static_cast<int>(part);
                for (int r = 1, x = d; x < m; x += d * (2*r + 1), ++r) {
                    const int sy = t.kernel[2*m-x];
                    if (sy == q || sy == int64_t(p)*q)
                        prime_pairs.push_back({static_cast<uint64_t>(q), m-x});
                }
            }
        }
    }

    void collect_two_primes(int m, int p, int q) {
        const int d = p*q;
        for (int s : {1, p, q, d}) {
            for (int r = 1, x = s; x < m; x += s * (2*r + 1), ++r) {
                if (d % t.kernel[2*m-x] == 0) prime_pairs.push_back({0, m-x});
            }
        }
    }

    template <typename Add>
    void square_center(int m, Add add) {
        // Ranges of key: 0 means no primes, 1..2*m-1 means a single prime,
        // and 2*m+product means two distinct primes.
        for (int x = 1; x < m; ++x) {
            const int y = 2*m-x;
            if (t.omega[x] > 2 || t.omega[y] > 2) continue;
            const int dx = t.kernel[x], dy = t.kernel[y];
            int p = 0, q = 0;
            if (dx == 1 || dy == 1 || dx == dy) {
                const int d = std::max(dx, dy);
                if (d > 1) {
                    const auto f = t.prime_factors(d);
                    p = f[0];
                    q = f[1];
                }
            } else if (t.omega[x] == 1 && t.omega[y] == 1) {
                p = dx;
                q = dy;
            } else if (t.omega[x] == 2 && dx % dy == 0) {
                const auto f = t.prime_factors(dx);
                p = f[0];
                q = f[1];
            } else if (t.omega[y] == 2 && dy % dx == 0) {
                const auto f = t.prime_factors(dy);
                p = f[0];
                q = f[1];
            } else {
                continue;
            }
            if (q) {
                prime_pairs.push_back({2ull*m + uint64_t(p)*q, m-x, p});
            } else {
                prime_pairs.push_back({static_cast<uint64_t>(p), m-x});
            }
        }
        std::sort(prime_pairs.begin(), prime_pairs.end());
        size_t free_end = 0;
        while (free_end < prime_pairs.size() && prime_pairs[free_end].key == 0) ++free_end;
        size_t single_end = free_end;
        while (single_end < prime_pairs.size() && prime_pairs[single_end].key < 2ull*m) ++single_end;
        for (size_t i = 0; i < free_end; ++i) {
            for (size_t j = i + 1; j < prime_pairs.size(); ++j) add(prime_pairs[i].value, prime_pairs[j].value);
        }
        for (size_t i = free_end; i < single_end; ++i) {
            for (size_t j = i + 1; j < single_end; ++j) add(prime_pairs[i].value, prime_pairs[j].value);
        }
        for (size_t i = single_end; i < prime_pairs.size();) {
            const size_t j = group_end(prime_pairs, i);
            const uint64_t d = prime_pairs[i].key - 2ull*m;
            const int p = prime_pairs[i].factor;
            for (uint64_t prime : {uint64_t(p), d / p}) {
                const auto begin = prime_pairs.begin() + free_end;
                const auto end = prime_pairs.begin() + single_end;
                const auto k = std::lower_bound(begin, end, Offset{prime, 0});
                for (auto v = k; v != end && v->key == prime; ++v) {
                    for (size_t u = i; u < j; ++u) add(prime_pairs[u].value, v->value);
                }
            }
            for (size_t u = i; u < j; ++u) {
                for (size_t v = u + 1; v < j; ++v) add(prime_pairs[u].value, prime_pairs[v].value);
            }
            i = j;
        }
    }

public:
    std::vector<Hit> hits;
    explicit Search(const Tables& tables) : t(tables) {}

    void center(int m) {
        factor_center(m);
        collect_twists(m);
        // Any three good opposite pairs include either the a,b pairs or the
        // b-a,a+b pairs. A good pair may contain only ones.
        equal_or_zero(twists, [&](int x, int y) {
            const auto [u, v] = std::minmax(x, y);
            keep(m, u, v, near_twist);
            if ((u+v) % 2 == 0) keep(m, (v-u)/2, (v+u)/2, near_twist);
        });
        // Seven square entries leave at least two completely square pairs.
        // Invert every possible assignment of their two distinct offsets.
        for (size_t i = 0; i < square_pairs.size(); ++i) {
            for (size_t j = i+1; j < square_pairs.size(); ++j) {
                const auto [u, v] = std::minmax(square_pairs[i], square_pairs[j]);
                keep(m, u, v, seven_squares);       // a, b
                keep(m, u, u+v, seven_squares);     // a, b-a
                keep(m, v, u+v, seven_squares);     // b-a, a
                keep(m, u, v-u, seven_squares);     // a, a+b
                keep(m, v-u, v, seven_squares);     // b-a, b
                keep(m, v-u, u, seven_squares);     // b, a+b
                if ((u+v) % 2 == 0) keep(m, (v-u)/2, (v+u)/2, seven_squares);
            }
        }
        if (t.omega[m] > 2) return;
        prime_pairs.clear();
        auto add = [&](int x, int y) {
            const auto [a, b] = std::minmax(x, y);
            // The orthogonal opposite pairs and center already satisfy the
            // prime limit. Test the other four entries before full reporting.
            if (a+b >= m || 2*a == b) return;
            if (t.omega[m-a-b] > 2 || t.omega[m+a+b] > 2 ||
                t.omega[m-b+a] > 2 || t.omega[m+b-a] > 2) return;
            keep(m, a, b, two_primes);
        };
        if (t.omega[m] == 0) {
            square_center(m, add);
        } else {
            const auto [p, q] = t.prime_factors(t.kernel[m]);
            if (q) collect_two_primes(m, p, q);
            else collect_one_prime(m, p);
            equal_or_zero(prime_pairs, add);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: census MIN_CENTER MAX_CENTER THREADS OUTPUT.tsv\n";
        return 2;
    }
    const int lower = std::stoi(argv[1]), upper = std::stoi(argv[2]), n = std::stoi(argv[3]);
    if (lower < 1 || upper < lower || upper > 30000000 || n < 1 || n > 8) return 2;
    const Tables table(2*upper);
    std::atomic<int> next{lower};
    std::vector<std::vector<Hit>> local(n);
    std::vector<std::thread> threads;
    constexpr int chunk = 256;
    auto worker = [&](int i) {
        Search search(table);
        for (int start = next.fetch_add(chunk); start <= upper; start = next.fetch_add(chunk)) {
            if ((start - lower) % 16384 == 0) std::cerr << "assigned center block starting " << start << '\n';
            const int end = std::min(start+chunk-1, upper);
            for (int m = start; m <= end; ++m) search.center(m);
        }
        local[i] = std::move(search.hits);
    };
    for (int i = 1; i < n; ++i) threads.emplace_back(worker, i);
    worker(0);
    for (auto& thread : threads) thread.join();
    std::vector<Hit> hits;
    for (auto& part : local) hits.insert(hits.end(), part.begin(), part.end());
    std::sort(hits.begin(), hits.end());
    hits.erase(std::unique(hits.begin(), hits.end()), hits.end());
    std::ofstream out(argv[4]);
    out << "m\ta\tb\tflags\tc1\tc2\tc3\tc4\tc5\tc6\tc7\tc8\tc9\n";
    for (const Hit& h : hits) {
        out << h.m << '\t' << h.a << '\t' << h.b << '\t' << h.flags;
        for (int c : h.parts) out << '\t' << c;
        out << '\n';
    }
    out.close();
    if (!out) return 1;
    std::cerr << "completed [" << lower << ',' << upper << "] with " << hits.size() << " hits\n";
}
