#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Int=__int128_t;
std::string decimal(Int n) {
    if (n<0) return "-"+decimal(-n);
    std::string out;
    do { out+=char('0'+n%10); n/=10; } while (n);
    std::reverse(out.begin(),out.end());
    return out;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int limit=std::stoi(argv[1]);
    std::vector<std::vector<Int>> positive(limit+1);
    for (int p=2; p*p<limit; ++p)
        for (int q=1+(p&1); q<p && p*p+q*q<=limit; q+=2) {
            if (std::gcd(p,q)!=1) continue;
            const int hyp=p*p+q*q;
            const Int delta=Int(4)*p*q*(p*p-q*q);
            for (int k=1; hyp*k<=limit; ++k)
                positive[hyp*k].push_back(delta*k*k);
        }
    std::vector<int> smallest(limit+1);
    for (int p=2; p<=limit; ++p) {
        if (smallest[p]!=0) continue;
        for (int n=p; n<=limit; n+=p)
            if (smallest[n]==0) smallest[n]=p;
    }
    uint64_t solutions=0;
    for (int e=1; e<=limit; ++e) {
        const int64_t m=int64_t(e)*e;
        auto& deltas=positive[e];
        if ((e&1)==0) {
            // x^2-y^2=2e^2 iff x=u+v, y=v-u, uv=e^2/2.
            std::vector<int64_t> divisors{1};
            for (int n=e; n>1;) {
                int p=smallest[n], exponent=0;
                do { n/=p; exponent+=2; } while (n%p==0);
                if (p==2) --exponent;
                const size_t count=divisors.size();
                for (int j=1; j<=exponent; ++j)
                    for (size_t i=0; i<count; ++i)
                        divisors.push_back(divisors[(j-1)*count+i]*p);
            }
            for (auto u:divisors) {
                auto v=m/2/u;
                if (u<v) deltas.push_back(Int(u)*u+Int(v)*v);
            }
        }
        if (deltas.size()<4) continue;
        std::sort(deltas.begin(),deltas.end());
        for (size_t j=0; j<deltas.size(); ++j)
            for (size_t k=j+1; k<deltas.size(); ++k) {
                Int a=deltas[j], b=deltas[k];
                if (a+b>deltas.back()) break;
                if (b==2*a) continue;
                if (!std::binary_search(deltas.begin(),deltas.end(),b-a)
                    || !std::binary_search(deltas.begin(),deltas.end(),a+b)) continue;
                if (++solutions>5) continue;
                std::cout << "center_root=" << e << " entries";
                for (Int x: std::array<Int,9>{m+a,m-a-b,m+b,m-a+b,m,m+a-b,m-b,m+a+b,m-a})
                    std::cout << ' ' << decimal(x);
                std::cout << std::endl;
            }
    }
    std::cout << "signed_integer_center_root<=" << limit << " solutions=" << solutions << std::endl;
}
