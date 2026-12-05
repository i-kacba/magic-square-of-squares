#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using I = int64_t;
using T = std::array<I,2>;
// Physical cells ABC/DEF/GHI: (a,-a-b,b; -a+b,0,a-b; -b,a+b,-a).
const int u[] = {1,-1,0,-1,0,1,0,1,-1};
const int v[] = {0,-1,1,1,0,-1,-1,1,0};
const int da[] = {1,0,1,1}, db[] = {0,1,1,-1};
I sq(I x) { return x*x; }
I root(I n) { I x=std::sqrt(double(n)); return x*x>n?x-1:(x+1)*(x+1)<=n?x+1:x; }
bool square(I n) { return (n>=0) && ((0x0202021202030213ULL>>(n&63))&1) && sq(root(n))==n; }
I tower(I x,I y) { I p=1; while (y%x==0) { y/=x; p*=x; } return p; }
I modpow(I x,I n,I p) { I r=1; for (;n;n>>=1,x=x*x%p) if(n&1) r=r*x%p; return r; }
bool localsq(I x,I p) {
    I g=tower(p,x);
    if (!square(g)) return false;
    x/=g;
    if(p==2) return x%8==1;
    return modpow(x%p,(p-1)/2,p)==1;
}
int c3(I n) { return n%3==1?1:-1; }
int c12(I n) { int r=n%12; return r==1||r==11?1:-1; }
bool valid(I m,I a,I b) { return a>b && b>0 && a!=2*b && a+b<m; }
struct Pair { I d; int g, next; };
std::vector<int> spf;
std::vector<bool> split, edge;
void primes(int n) {
    spf.resize(n+1); split.resize(n+1,true); edge.resize(n+1,true);
    for(int p=2;p<=n;p++) if(!spf[p]) {
        for(int j=p;j<=n;j+=p) {
            if(!spf[j]) spf[j]=p;
            if(p%4!=1) split[j]=false;
            if(p%8!=1 && p%8!=7) edge[j]=false;
        }
    }
}
void emit(I m,I a,I b,const std::string& stage) {
    a=std::abs(a);b=std::abs(b);if(a<b) std::swap(a,b);
    if(!valid(m,a,b)) return;
    int n=0, bits=0; I content=0;
    for(int j=0;j<9;j++) {
        I x=m+u[j]*a+v[j]*b;
        if(square(x)) { n++; bits|=1<<j; content=std::gcd(content,root(x)); }
    }
    if(n>=6 && (content==1 || (content==2 && (m%4 || a%4 || b%4)))) std::cout<<m<<'\t'<<a<<'\t'<<b<<'\t'<<bits<<'\t'<<stage<<'\n';
}
void center(int limit,bool sieve_only) {
    primes(int(limit*1.415)+2);
    std::vector<int> head(limit+1,-1);
    std::vector<Pair> all;
    for(I p=2;p*p<=limit;p++) for(I q=1; q<p && p*p+q*q<=limit;q++) {
        if((p-q)%2==0 || std::gcd(p,q)!=1) continue;
        I n=p*p+q*q,d=4*p*q*(p*p-q*q);
        for(I g=1;g*n<=limit;g+=2) if(g%3!=0 && (!sieve_only || split[g*n])) {
            int e=g*n; all.push_back({d*g*g,int(g),head[e]}); head[e]=int(all.size()-1);
        }
    }
    I eligible=0, six=0, support=0, extended=0, deep=0, allprim=0, oldexample=0;
    I dyadic_pass=0, edge_local_pass=0, small_local_pass=0;
    I allprim_eligible=0, allprim_extended=0;
    const int extra[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131};
    for(I e=1;e<=limit;e++) {
        if(head[e]<0 || all[head[e]].next<0) continue;
        std::vector<int> factors;
        int depth=0;bool balance=true;
        if(split[e]) for(I t=e;t>1;) {
            int p=spf[t]; factors.push_back(p); I g=tower(p,t); t/=g;
            for(I f=g;f>1;f/=p) depth++;
            if((__int128)g*g*g*g>=(__int128)3*e*e) balance=false;
        }
        bool supp=factors.size()>=4 || (factors.size()==3 && depth>=5);
        I m=e*e;
        for(int r=head[e];r>=0;r=all[r].next) for(int s=all[r].next;s>=0;s=all[s].next) {
            auto [d,g,_]=all[r];auto [f,h,__]=all[s];
            // Every nontrivial common scale would already divide the two directions.
            if(std::gcd(g,h)>1) continue;
            if(!sieve_only) for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
                int det=da[i]*db[j]-da[j]*db[i];
                for(int sgn:{-1,1}) for(int order:{0,1}) {
                    I x=order?f:d,y=sgn*(order?d:f);
                    I a=(x*db[j]-y*db[i])/det,b=(da[i]*y-da[j]*x)/det;
                    if (valid(m,a,b)) emit(m,a,b,"center-two");
                }
            }
            if(!supp || !balance) continue;
            I H=std::max(d,f),K=std::min(d,f),a=(H+K)/2,b=(H-K)/2;
            if(!valid(m,a,b)) continue;
            support++;
            std::array<I,4> corners{m+a,m+b,m-b,m-a};
            auto at=[&](I p){return std::all_of(corners.begin(),corners.end(),[&](I x){return localsq(x,p);});};
            if(!at(2)||!at(3)||!std::all_of(factors.begin(),factors.end(),at)) continue;
            eligible++;
            I B=root(m-H),D=root(m-K),F=root(m+K),J=root(m+H);
            I gA=std::gcd(F,J),gC=std::gcd(D,J),gG=std::gcd(B,F),gI=std::gcd(B,D);
            I ga2=std::gcd(a,m),gb2=std::gcd(b,m);
            int A=c12(F/gA)*c12(J/gA)*c12(gA), C=c12(D/gC)*c12(J/gC)*c12(gC);
            int G=c12(B/gG)*c12(F/gG)*c12(gG), Z=c12(B/gI)*c12(D/gI)*c12(gI);
            bool primitive=g==1 && h==1 && gA==1 && gC==1 && gG==1 && gI==1 && ga2==1 && gb2==1;
            allprim_eligible+=primitive;
            if(!(A*C*c12(B)==1 && G*Z*c12(J)==1 && A*G*c12(D)==1 && C*Z*c12(F)==1 &&
                 square(ga2) && square(gb2) && A*Z*c12(e)==c3(root(ga2)) && C*G*c12(e)==c3(root(gb2)))) continue;
            six++;
            bool all_edge=edge[B]&&edge[D]&&edge[F]&&edge[J];
            bool congr=!primitive || (e%24==1 && a%336==0 && b%336==0);
            bool dyadic=true;
            for(int i=0;i<4;i++) {
                const I gcds[]={gA,gC,gG,gI};
                const I steps[]={b,a,a,b};
                dyadic &= corners[i]/sq(gcds[i])%16 == (1+steps[i])%16;
            }
            dyadic_pass+=dyadic;
            std::vector<int> edge_primes;
            for(I n:{B,D,F,J}) for(I t=n;t>1;) {int p=spf[t]; edge_primes.push_back(p);t/=tower(p,t);}
            bool edges_local=std::all_of(edge_primes.begin(),edge_primes.end(),at);
            bool small_local=std::all_of(std::begin(extra),std::end(extra),at);
            edge_local_pass+=edges_local;
            small_local_pass+=small_local;
            extended+=all_edge && congr && dyadic;
            deep+=all_edge && congr && dyadic && edges_local && small_local;
            allprim+=primitive;allprim_extended+=primitive && all_edge && congr && dyadic && edges_local && small_local;
            if(e==4935457) oldexample++;
            std::cerr<<"SURV "<<e<<' '<<H<<' '<<K<<" line_primitive="<<primitive<<" edge_split="<<all_edge<<" primitive_congruence="<<congr<<" dyadic="<<dyadic<<" edge_local="<<edges_local<<" small_local="<<small_local<<" fail_p=";
            for(int p:edge_primes) if(!at(p)) std::cerr<<p<<',';
            for(int p:extra) if(!at(p)) std::cerr<<p<<',';
            std::cerr<<'\n';
        }
    }
    std::cerr<<"centers<="<<limit<<" directions="<<all.size()<<" support="<<support<<" eligible="<<eligible<<" six="<<six<<" after_root_and_all_primitive="<<extended<<" dyadic_pass="<<dyadic_pass<<" edge_local_pass="<<edge_local_pass<<" small_local_pass="<<small_local_pass<<" after_extra_local="<<deep<<" all_primitive_eligible="<<allprim_eligible<<" all_primitive_six="<<allprim<<" all_primitive_final="<<allprim_extended<<" old_example_seen="<<oldexample<<'\n';
}
void nocenter(int limit) {
    std::vector<I> all;
    for(I x=1;x<limit;x++) for(I z=x+2;z<=limit;z+=2) {
        I m=(x*x+z*z)/2, d=(z*z-x*x)/2;
        all.push_back((m<<32)|d);
    }
    std::sort(all.begin(),all.end());
    for(size_t begin=0,end;begin<all.size();begin=end) {
        I m=all[begin]>>32;
        for(end=begin+1;end<all.size() && all[end]>>32==m;end++) {}
        if(square(m)) continue;
        for(size_t l=begin;l<end;l++) for(size_t r=l+1;r<end;r++) {
            I d=all[l]&0xffffffff,f=all[r]&0xffffffff;
            for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
                int det=da[i]*db[j]-da[j]*db[i];
                for(int sg:{-1,1}) for(int order:{0,1}) {
                    I x=order?f:d,y=sg*(order?d:f);
                    I an=x*db[j]-y*db[i],bn=da[i]*y-da[j]*x;
                    if (an%det||bn%det) continue;
                    I a=an/det,b=bn/det;
                    if(valid(m,a,b)) emit(m,a,b,"nonsquare-center");
                }
            }
        }
    }
    std::cerr<<"noncenter root cap="<<limit<<" pairs="<<all.size()<<'\n';
}
// With exactly one central AP and six squares, each other opposite pair
// contributes one square. Fix a direction and one of those six remaining roots.
void one(int limit) {
    for(I p=2;p*p<=limit;p++) for(I q=1;q<p && p*p+q*q<=limit;q++) {
        if((p-q)%2==0 || std::gcd(p,q)!=1) continue;
        I n=p*p+q*q,d0=4*p*q*(p*p-q*q);
        for(I g=1;g*n<=limit;g++) {
            I e=g*n,m=e*e,d=d0*g*g;
            for(I x=1;x*x<2*m;x++) {
                I f=std::abs(x*x-m);
                // Canonical orientation a>b>0, direction order a,b,a+b,a-b.
                for(auto [a,b]:{T{d,f},T{f,d},T{f,d-f},T{f,f-d}}) {
                    if(valid(m,a,b)) emit(m,a,b,"center-one");
                }
            }
        }
    }
}
int main(int argc,char** argv) {
    if(argc!=3) return 1;
    std::string method=argv[1]; int cap=std::atoi(argv[2]);
    if(method=="center" || method=="sieve") center(cap,method=="sieve");
    else if(method=="nocenter" && cap<46000) nocenter(cap);
    else if(method=="one") one(cap);
    else return 1;
}
