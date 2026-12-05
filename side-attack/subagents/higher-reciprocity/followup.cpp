// Enumerate the same population after the necessary corner-norm filter.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

struct Arc {
    uint64_t d;
    int32_t e, lo, hi, k, p, q;
};

std::vector<int> smallest_prime_factors(int limit) {
    std::vector<int> primes(limit + 1);
    for (int p = 2; p <= limit; ++p) {
        if (primes[p]) continue;
        primes[p] = p;
        for (int64_t n = int64_t(p) * p; n <= limit; n += p) {
            if (!primes[n]) primes[n] = p;
        }
    }
    return primes;
}

uint64_t inert_square(int n, const std::vector<int>& factors) {
    uint64_t prod = 1;
    while (n > 1) {
        const int p = factors[n];
        if (p % 4 == 3) prod *= p;
        n /= p;
    }
    return prod * prod;
}

void print_arc(const Arc& arc) {
    std::cout << '[' << arc.d << ',' << arc.lo << ',' << arc.hi << ','
              << arc.k << ',' << arc.p << ',' << arc.q << ']';
}

int main(int argc, char** argv) {
    const int limit = argc >= 2 ? std::atoi(argv[1]) : 5000000;
    if (limit < 5 || limit > 50000000) return 1;
    std::vector<Arc> arcs;
    arcs.reserve(size_t(limit) * 5 / 2);
    for (int p = 2; p * p < limit; ++p) {
        for (int q = 1 + (p % 2); q < p && p * p + q * q <= limit; q += 2) {
            if (std::gcd(p, q) != 1) continue;
            const int e0 = p * p + q * q;
            const int lo0 = std::abs(p * p - 2 * p * q - q * q);
            const int hi0 = p * p + 2 * p * q - q * q;
            for (int k = 1; k <= limit / e0; ++k) {
                // On an eligible globally primitive pair e is coprime to 6.
                if (std::gcd(k * e0, 6) != 1) continue;
                const int e = k * e0, lo = k * lo0;
                arcs.push_back({uint64_t(e) * e - uint64_t(lo) * lo, e, lo, k * hi0, k, p, q});
            }
        }
    }
    std::sort(arcs.begin(), arcs.end(), [](const Arc& x, const Arc& y) {
        return x.e < y.e || (x.e == y.e && x.d < y.d);
    });
    const auto factors = smallest_prime_factors(int(std::sqrt(2.0) * limit) + 1);
    uint64_t before_filter = 0, after_filter = 0;
    for (size_t first = 0, last = 0; first < arcs.size(); first = last) {
        const int e = arcs[first].e;
        const uint64_t m = uint64_t(e) * e;
        while (last < arcs.size() && arcs[last].e == e) ++last;
        for (size_t i = first; i + 1 < last; ++i) {
            const Arc& x = arcs[i];
            const auto xlo = inert_square(x.lo, factors), xhi = inert_square(x.hi, factors);
            for (size_t j = i + 1; j < last; ++j) {
                const Arc& y = arcs[j];
                if (x.d + y.d >= m) break;
                if (y.d == 2 * x.d || std::gcd(x.k, y.k) != 1) continue;
                ++before_filter;
                if (y.d % xlo || y.d % xhi || x.d % inert_square(y.lo, factors)
                    || x.d % inert_square(y.hi, factors)) continue;
                ++after_filter;
                std::cout << "{\"e\":" << e << ",\"x\":";
                print_arc(x);
                std::cout << ",\"y\":";
                print_arc(y);
                std::cout << ",\"t\":[" << m + x.d + y.d << ',' << m - x.d - y.d
                          << ',' << m + y.d - x.d << ',' << m - y.d + x.d << "]}\n";
            }
        }
    }
    std::cerr << "e <= " << limit << ": " << before_filter << " eligible rows, "
              << after_filter << " corner-admissible, " << arcs.size() << " arcs\n";
}
