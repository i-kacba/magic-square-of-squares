// Count cliques of roots whose pairwise quadratic means are integral squares.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <numeric>
#include <string_view>
#include <vector>

// For coprime odd roots the half-sum and half-difference are the legs
// of a primitive Pythagorean triple. Either ordering gives the same edge.
template<class Emit>
void edges(int limit, Emit emit) {
    for (int p = 2; 1LL*p*p <= limit; ++p) {
        for (int q = 1 + p%2; q < p; q += 2) {
            const int64_t odd = 1LL*p*p - 1LL*q*q;
            const int64_t even = 2LL*p*q;
            const int64_t hi = odd + even;
            if (hi > limit) break;
            if (std::gcd(p,q) != 1) continue;
            const int64_t lo = odd > even ? odd-even : even-odd;
            for (int64_t k = 1; k*hi <= limit; ++k)
                emit(static_cast<int>(k*lo), static_cast<int>(k*hi));
        }
    }
}

int main(int argc, char **argv) {
    int limit = 0;
    if (argc != 2) return 2;
    const std::string_view input(argv[1]);
    const auto parsed = std::from_chars(input.begin(), input.end(), limit);
    if (parsed.ec != std::errc{} || parsed.ptr != input.end() || limit < 1) return 2;

    std::vector<size_t> offset(static_cast<size_t>(limit)+2);
    edges(limit, [&](int x, int) { ++offset[x+1]; });
    std::partial_sum(offset.begin(), offset.end(), offset.begin());
    std::vector<int> neighbors(offset.back());
    {
        auto cursor = offset;
        edges(limit, [&](int x, int y) { neighbors[cursor[x]++] = y; });
    }
    for (int x = 1; x <= limit; ++x) {
        const auto first = neighbors.begin()+offset[x], last = neighbors.begin()+offset[x+1];
        std::sort(first,last);
        if (std::adjacent_find(first,last) != last) return 1;
    }
    uint64_t triangles = 0, primitive = 0, cliques = 0;
    std::vector<int> common;
    for (int x = 1; x <= limit; ++x) {
        const auto last = neighbors.begin()+offset[x+1];
        for (auto it = neighbors.begin()+offset[x]; it != last; ++it) {
            const int y = *it;
            common.clear();
            std::set_intersection(it+1, last, neighbors.begin()+offset[y],
                                  neighbors.begin()+offset[y+1], std::back_inserter(common));
            for (auto z = common.begin(); z != common.end(); ++z) {
                ++triangles;
                if (std::gcd(std::gcd(x,y),*z) == 1) ++primitive;
                for (auto w = z+1; w != common.end(); ++w) {
                    if (std::binary_search(neighbors.begin()+offset[*z],
                                           neighbors.begin()+offset[*z+1], *w)) {
                        ++cliques;
                        std::cout << "K4 " << x << ' ' << y << ' ' << *z << ' ' << *w << '\n';
                    }
                }
            }
        }
    }
    std::cout << "max_root=" << limit << " edges=" << neighbors.size()
              << " triangles=" << triangles << " primitive_triangles=" << primitive
              << " K4=" << cliques << '\n';
}
