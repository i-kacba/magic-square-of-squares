#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct Edge { int lo, hi; };

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int n = std::stoi(argv[1]);
    std::vector<Edge> primitive;
    uint64_t edge_count=0;
    for (int p=2; int64_t(p)*p<n; ++p) {
        for (int q=1+(p&1); q<p; q+=2) {
            const int a=p*p-q*q, b=2*p*q, hi=a+b;
            if (hi>n) break; // p^2+2pq-q^2 strictly increases in q<p.
            if (std::gcd(p,q)!=1) continue;
            const int lo=std::abs(a-b);
            primitive.push_back({lo,hi});
            edge_count+=n/hi;
        }
    }
    std::vector<uint32_t> offsets(n+2);
    for (auto [lo,hi] : primitive)
        for (int x=lo, y=hi; y<=n; x+=lo, y+=hi)
            ++offsets[x];
    for (int x=1; x<=n+1; ++x) offsets[x]+=offsets[x-1];
    if (offsets[n+1]!=edge_count) return 3;
    std::vector<int> neighbors(edge_count);
    for (auto [lo,hi] : primitive)
        for (int x=lo, y=hi; y<=n; x+=lo, y+=hi)
            neighbors[--offsets[x]]=y;
    for (int x=1; x<=n; ++x)
        std::sort(neighbors.begin()+offsets[x],neighbors.begin()+offsets[x+1]);

    uint64_t triangles=0, primitive_triangles=0, cliques=0, balanced=0;
    std::vector<int> common;
    for (int x=1; x<=n; ++x)
        for (uint32_t i=offsets[x]; i+1<offsets[x+1]; ++i) {
            int y=neighbors[i];
            common.clear();
            std::set_intersection(neighbors.begin()+i+1, neighbors.begin()+offsets[x+1],
                                  neighbors.begin()+offsets[y], neighbors.begin()+offsets[y+1],
                                  std::back_inserter(common));
            for (size_t j=0; j<common.size(); ++j) {
                int z=common[j];
                ++triangles;
                if (std::gcd(x,std::gcd(y,z))==1) {
                    ++primitive_triangles;
                    std::cout << x << ' ' << y << ' ' << z << '\n';
                }
                for (size_t k=j+1; k<common.size(); ++k) {
                    int w=common[k];
                    if (!std::binary_search(neighbors.begin()+offsets[z], neighbors.begin()+offsets[z+1], w)) continue;
                    ++cliques;
                    auto sq=[](int v) { return int64_t(v)*v; };
                    if (sq(x)+sq(w)==sq(y)+sq(z)) {
                        ++balanced;
                        if (balanced<=10) std::cout << "balanced " << x << ' ' << y << ' ' << z << ' ' << w << '\n';
                    }
                }
            }
        }
    std::cout << "N=" << n << " edges=" << edge_count << " triangles=" << triangles
              << " primitive_triangles=" << primitive_triangles << " K4=" << cliques
              << " balanced_K4=" << balanced << '\n';
}
