#include <algorithm>
#include <array>
#include <iostream>
#include <cstdint>
#include <numeric>
#include <unordered_map>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int limit=std::stoi(argv[1]), quartic_limit=std::stoi(argv[2]);
    std::vector<int> cls(2*limit+1);
    std::iota(cls.begin(),cls.end(),0);
    for (int i=2; i*i<=2*limit; ++i) {
        if (cls[i]!=i) continue;
        for (int j=i*i; j<=2*limit; j+=i*i)
            while ((cls[j]%(i*i))==0) cls[j]/=i*i;
    }
    auto display=[&](int degree,int m,int a,int b) {
        std::array<int,9> grid{m+a,m-a-b,m+b,m-a+b,m,m+a-b,m-b,m+a+b,m-a};
        std::cout << "degree=" << degree << " m=" << m << " offsets=" << a << ',' << b << " entries";
        for (int x:grid) std::cout << ' ' << x << '[' << cls[x] << ']';
        std::cout << std::endl;
    };
    bool quartic_found=false;
    uint64_t quadratic_found=0;
    for (int m=1; m<=limit; ++m) {
        std::unordered_map<int,std::vector<int>> deltas;
        std::vector<int> rational;
        const int center_class=cls[m];
        for (int a=1; a<m; ++a) {
            const int x=cls[m-a],y=cls[m+a];
            if (center_class!=1) {
                if ((x==1 || x==center_class) && (y==1 || y==center_class)) rational.push_back(a);
            } else if (x==1 && y==1) {
                rational.push_back(a);
            } else if (x==1 || y==1 || x==y) {
                deltas[std::max(x,y)].push_back(a);
            }
        }
        auto check=[&](const std::vector<int>& v) {
            for (size_t j=0; j<v.size(); ++j)
                for (size_t k=j+1; k<v.size(); ++k) {
                    const int a=v[j], b=v[k];
                    if (b==2*a || b+a>=m) continue;
                    if (std::binary_search(v.begin(),v.end(),b-a)
                        && std::binary_search(v.begin(),v.end(),b+a)) {
                        ++quadratic_found;
                        if (quadratic_found<=10) display(2,m,a,b);
                    }
                }
        };
        check(rational);
        for (auto& [d,v]:deltas) {
            if (v.size()+rational.size()<4) continue;
            v.insert(v.end(),rational.begin(),rational.end());
            std::sort(v.begin(),v.end());
            check(v);
        }
        if (m>quartic_limit || quartic_found) continue;
        for (int a=1; 2*a<m && !quartic_found; ++a)
            for (int b=a+1; b+a<m; ++b) {
                if (b==2*a) continue;
                std::array<int,9> classes{center_class,cls[m-a],cls[m+a],cls[m-b],cls[m+b],
                    cls[m-a-b],cls[m+a+b],cls[m-b+a],cls[m+b-a]};
                int d=1,e=1;
                int64_t de=1;
                bool valid=true;
                for (int x:classes) {
                    if (x==1 || x==d || x==e || x==de) continue;
                    if (d==1) d=x;
                    else if (e==1) {
                        e=x;
                        const int common=std::gcd(d,e);
                        de=int64_t(d/common)*(e/common);
                    } else { valid=false; break; }
                }
                if (valid) {
                    display(e==1 ? (d==1 ? 1 : 2) : 4,m,a,b);
                    quartic_found=true;
                    break;
                }
            }
    }
    std::cout << "center<=" << limit << " quadratic_solutions=" << quadratic_found
              << " quartic_found=" << quartic_found << std::endl;
}
