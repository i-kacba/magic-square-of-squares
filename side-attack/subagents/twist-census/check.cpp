#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int lower = std::stoi(argv[1]), upper = std::stoi(argv[2]);
    std::vector<int> part(2*upper+1);
    std::iota(part.begin(), part.end(), 0);
    for (int p = 2; p*p <= 2*upper; ++p) {
        for (int x = p*p; x <= 2*upper; x += p*p) {
            while (part[x] % (p*p) == 0) part[x] /= p*p;
        }
    }
    std::vector<std::vector<int>> factors(part.size());
    for (int x = 1; x <= 2*upper; ++x) {
        int n = part[x];
        for (int p = 2; p <= n; ++p) {
            if (n % p == 0) {
                factors[x].push_back(p);
                n /= p;
            }
        }
    }
    std::cout << "m\ta\tb\tflags\tc1\tc2\tc3\tc4\tc5\tc6\tc7\tc8\tc9\n";
    for (int m = lower; m <= upper; ++m) {
        for (int a = 1; 2*a < m; ++a) {
            for (int b = a+1; a+b < m; ++b) {
                if (std::gcd(std::gcd(m, a), b) != 1) continue;
                const std::array<int, 9> entries = {
                    m+a, m-a-b, m+b, m-a+b, m, m+a-b, m-b, m+a+b, m-a
                };
                std::set<int> distinct(entries.begin(), entries.end());
                if (distinct.size() != 9) continue;
                std::array<int, 9> c{};
                for (int i = 0; i < 9; ++i) c[i] = part[entries[i]];
                const int squares = std::count(c.begin(), c.end(), 1);
                int max_count = squares;
                for (int d : c) {
                    if (d != 1) {
                        const int count = squares + std::count(c.begin(), c.end(), d);
                        max_count = std::max(max_count, count);
                    }
                }
                std::set<int> primes;
                for (int x : entries) {
                    primes.insert(factors[x].begin(), factors[x].end());
                }
                const unsigned flags = (max_count == 9) + 2*(primes.size() <= 2)
                                       + 4*(squares >= 7) + 8*(max_count >= 8);
                if (!flags) continue;
                std::cout << m << '\t' << a << '\t' << b << '\t' << flags;
                for (int d : c) std::cout << '\t' << d;
                std::cout << '\n';
            }
        }
    }
}
