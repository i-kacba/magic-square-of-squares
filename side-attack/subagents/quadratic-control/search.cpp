#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

struct Pair {
    int a, b;
    auto operator<=>(const Pair&) const = default;
};
Pair operator+(Pair x, Pair y) { return {x.a+y.a, x.b+y.b}; }
Pair operator-(Pair x, Pair y) { return {x.a-y.a, x.b-y.b}; }
Pair operator-(Pair x) { return {-x.a,-x.b}; }
std::ostream& operator<<(std::ostream& out, Pair x) { return out << '(' << x.a << ',' << x.b << ')'; }

struct Hash {
    size_t operator()(Pair x) const {
        uint64_t k = uint32_t(x.a) | (uint64_t(uint32_t(x.b)) << 32);
        k ^= k >> 30; k *= 0xbf58476d1ce4e5b9ULL;
        k ^= k >> 27; k *= 0x94d049bb133111ebULL;
        return k ^ (k >> 31);
    }
};

Pair square(Pair root, int s, int p) {
    auto [a,b] = root;
    return {a*a+p*b*b, 2*a*b+s*b*b};
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int d = std::stoi(argv[1]), h = std::stoi(argv[2]);
    // Basis (1, omega) of the integers of Q(sqrt(d)); omega^2=s*omega+p.
    const int s = ((d-1)%4 == 0), p = s ? (d-1)/4 : d;
    struct Entry { Pair value, root; int residue; };
    constexpr int mod = 23;
    auto residue = [](Pair v) {
        return ((v.a%mod+mod)%mod)*mod + ((v.b%mod+mod)%mod);
    };
    bool endpoint_sum[mod*mod][mod*mod] = {};
    bool twice_square[mod*mod] = {};
    for (int a=0; a<mod; ++a)
        for (int b=0; b<mod; ++b) {
            Pair v = square({a,b},s,p);
            twice_square[residue(v+v)] = true;
        }
    for (int x=0; x<mod*mod; ++x)
        for (int y=0; y<mod*mod; ++y)
            endpoint_sum[x][y] = twice_square[residue({x/mod+y/mod,x%mod+y%mod})];

    std::array<std::vector<Entry>,4> entries;
    std::unordered_map<Pair,int,Hash> square_index;
    std::vector<std::vector<Pair>> deviations;
    std::vector<Pair> centers;
    std::vector<Pair> roots;
    for (int a=0; a<=h; ++a)
        for (int b=a ? -h : 1; b<=h; ++b) {
            Pair root{a,b}, value=square(root,s,p);
            int i = centers.size();
            if (!square_index.emplace(value,i).second) return 3;
            centers.push_back(value);
            roots.push_back(root);
            deviations.emplace_back();
            entries[2*(value.a&1)+(value.b&1)].push_back({value,root,residue(value)});
        }
    uint64_t progressions=0;
    for (auto& parity : entries)
        for (size_t i=0; i<parity.size(); ++i) {
            const Entry& x=parity[i];
            const bool* valid=endpoint_sum[x.residue];
            for (size_t j=0; j<i; ++j) {
                const Entry& y=parity[j];
                if (!valid[y.residue]) continue;
                Pair center{(x.value.a+y.value.a)/2,(x.value.b+y.value.b)/2};
                auto c=square_index.find(center);
                if (c==square_index.end()) continue;
                Pair delta=x.value-center;
                deviations[c->second].push_back(std::max(delta,-delta));
                ++progressions;
            }
        }
    uint64_t examples=0;
    size_t max_deviations=0;
    for (size_t i=0; i<centers.size(); ++i) {
        auto& deltas=deviations[i];
        max_deviations=std::max(max_deviations,deltas.size());
        if (deltas.size()<4) continue;
        std::sort(deltas.begin(),deltas.end());
        for (size_t j=0; j<deltas.size(); ++j)
            for (size_t k=j+1; k<deltas.size(); ++k) {
                Pair a=deltas[j], b=deltas[k], sum=a+b, diff=b-a;
                if (diff==a || diff==b) continue;
                if (!std::binary_search(deltas.begin(),deltas.end(),sum)
                    || !std::binary_search(deltas.begin(),deltas.end(),diff)) continue;
                ++examples;
                if (examples>5) continue;
                Pair m=centers[i];
                std::array<Pair,9> grid{m+a,m-sum,m+b,m+diff,m,m-diff,m-b,m+sum,m-a};
                std::cout << "d=" << d << " grid\n";
                for (int j=0; j<9; ++j)
                    std::cout << grid[j] << "=" << roots[square_index.at(grid[j])] << "^2"
                              << (j%3 == 2 ? "\n" : " ");
                constexpr int lines[8][3]={{0,1,2},{3,4,5},{6,7,8},{0,3,6},{1,4,7},{2,5,8},{0,4,8},{2,4,6}};
                for (const auto& line : lines)
                    std::cout << grid[line[0]]+grid[line[1]]+grid[line[2]] << ' ';
                std::cout << '\n';
            }
    }
    std::cout << "d=" << d << " H=" << h << " square_count=" << centers.size()
              << " progressions=" << progressions << " max_deviations=" << max_deviations
              << " examples=" << examples << std::endl;
}
