// Independent check of q = 0 on the 128-fold quasi-etale cover of the magic-square surface V.
// See qcheck.cpp for the statement.  This version imposes the correct vanishing ORDER:
// parallel progressions L, L' in T share components of Gamma_L, Gamma_L', and a form must vanish
// to order k along a component lying on k of the curves Gamma_L, L in T.  Order k is tested on
// arcs transversal to the degenerate locus: (a,b) -> (a + eps*ta, b + eps*tb), roots expanded
// as power series in eps modulo eps^3.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <random>
using namespace std;
typedef unsigned long long u64;
static const u64 P = 1000003ULL; // prime, 3 mod 4
static u64 pw(u64 b, u64 e){ u64 r=1; b%=P; while(e){ if(e&1) r=r*b%P; b=b*b%P; e>>=1;} return r; }
static bool issq(u64 n){ return pw(n,(P-1)/2)==1; }
static u64 sqrtp(u64 n){ return pw(n,(P+1)/4); }
struct Ser { u64 c[3]; };
static Ser mul(const Ser& A, const Ser& B){ Ser R; R.c[0]=A.c[0]*B.c[0]%P; R.c[1]=(A.c[0]*B.c[1]+A.c[1]*B.c[0])%P; R.c[2]=(A.c[0]*B.c[2]+A.c[1]*B.c[1]%P+A.c[2]*B.c[0])%P; return R; }
int CI[9], CJ[9], LINES[8][3];
int main(int argc, char** argv){
    int k=0; for(int i=-1;i<=1;i++) for(int j=-1;j<=1;j++){ CI[k]=i; CJ[k]=j; k++; }
    auto id=[&](int i,int j){ return (i+1)*3+(j+1); };
    int n=0;
    for(int i=-1;i<=1;i++){ LINES[n][0]=id(i,-1); LINES[n][1]=id(i,0); LINES[n][2]=id(i,1); n++; }   // step b
    for(int j=-1;j<=1;j++){ LINES[n][0]=id(-1,j); LINES[n][1]=id(0,j); LINES[n][2]=id(1,j); n++; }   // step a
    LINES[n][0]=id(-1,-1); LINES[n][1]=id(0,0); LINES[n][2]=id(1,1); n++;                             // step a+b
    LINES[n][0]=id(-1,1); LINES[n][1]=id(0,0); LINES[n][2]=id(1,-1); n++;                             // step a-b
    // four degenerate directions: lines in it, the locus (a,b) = s*(da,db), transversal (ta,tb)
    struct Dir { vector<int> lines; int da, db, ta, tb; };
    vector<Dir> dirs = { {{0,1,2}, 1,0, 0,1}, {{3,4,5}, 0,1, 1,0}, {{6}, 1,-1, 0,1}, {{7}, 1,1, 0,1} };
    mt19937_64 rng(2026);
    int base[3]={id(0,0), id(1,0), id(0,1)};
    vector<int> others; for(int c=0;c<9;c++) if(c!=base[0]&&c!=base[1]&&c!=base[2]) others.push_back(c);
    int pts = argc>1 ? atoi(argv[1]) : 6000;
    int tlo = argc>2 ? atoi(argv[2]) : 1, thi = argc>3 ? atoi(argv[3]) : 255;
    const u64 inv2=(P+1)/2, inv8=pw(8,P-2);
    int bad=0,total=0;
    for(int T=tlo;T<=thi;T++){
        int sz=__builtin_popcount(T); if(sz%2 || sz==0) continue;
        int deg=3+sz/2;
        vector<array<int,9>> mons;
        for(int mask=0;mask<64;mask++){
            int jn=__builtin_popcount(mask); if(jn>deg) continue;
            int rem=deg-jn;
            for(int al=0;al<=rem;al++) for(int be=0;al+be<=rem;be++){
                array<int,9> e; e.fill(0);
                e[base[0]]=al; e[base[1]]=be; e[base[2]]=rem-al-be;
                for(int t=0;t<6;t++) if(mask>>t&1) e[others[t]]=1;
                mons.push_back(e);
            }
        }
        int N=mons.size();
        vector<vector<u64>> piv(N); vector<char> has(N,0); int rank=0;
        auto insert=[&](vector<u64>& row){
            for(int c=0;c<N;c++){
                if(!row[c]) continue;
                if(has[c]){ u64 f=P-row[c]; const vector<u64>& pr=piv[c]; for(int cc=c;cc<N;cc++) if(pr[cc]) row[cc]=(row[cc]+f*pr[cc])%P; }
                else { u64 inv=pw(row[c],P-2); for(int cc=c;cc<N;cc++) row[cc]=row[cc]*inv%P; piv[c]=row; has[c]=1; rank++; return true; }
            }
            return false;
        };
        for(const Dir& D: dirs){
            bool any=false; for(int L: D.lines) if(T>>L&1) any=true;
            if(!any) continue;
            int got=0, stall=0;
            while(got<pts && stall<3000){
                u64 m=rng()%P, s=rng()%P;
                long long a=(long long)s*D.da, b=(long long)s*D.db;
                u64 val[9], rt[9]; bool ok=true;
                for(int c=0;c<9;c++){
                    long long v=((long long)m + CI[c]*a + CJ[c]*b)%(long long)P; if(v<0) v+=P;
                    if(v==0 || !issq(v)){ ok=false; break; }
                    val[c]=v; rt[c]=sqrtp(v);   // equal values -> equal roots
                }
                if(!ok) continue;
                int sg[9]; for(int c=0;c<9;c++) sg[c]=(rng()&1)?1:-1;
                int mult=0;
                for(int L: D.lines) if(T>>L&1){
                    if(sg[LINES[L][0]]==sg[LINES[L][2]] && sg[LINES[L][1]]==-sg[LINES[L][0]]) mult++;
                }
                if(mult==0) continue;
                got++;
                Ser x[9];
                for(int c=0;c<9;c++){
                    long long w=CI[c]*D.ta + CJ[c]*D.tb; u64 wm=(w%(long long)P+P)%P;
                    u64 r=rt[c], ri=pw(r,P-2);
                    u64 c0=r, c1=wm*inv2%P*ri%P, c2=(P - wm*wm%P*inv8%P*ri%P*ri%P*ri%P)%P;
                    if(sg[c]<0){ c0=(P-c0)%P; c1=(P-c1)%P; c2=(P-c2)%P; }
                    x[c].c[0]=c0; x[c].c[1]=c1; x[c].c[2]=c2;
                }
                // powers
                vector<array<Ser,12>> pwt(9);
                for(int c=0;c<9;c++){ pwt[c][0].c[0]=1; pwt[c][0].c[1]=0; pwt[c][0].c[2]=0; for(int e=1;e<12;e++) pwt[c][e]=mul(pwt[c][e-1],x[c]); }
                vector<vector<u64>> rows(mult, vector<u64>(N));
                for(int q=0;q<N;q++){
                    Ser v; v.c[0]=1; v.c[1]=0; v.c[2]=0;
                    for(int c=0;c<9;c++) if(mons[q][c]) v=mul(v,pwt[c][mons[q][c]]);
                    for(int t=0;t<mult;t++) rows[t][q]=v.c[t];
                }
                bool grew=false;
                for(int t=0;t<mult;t++) if(insert(rows[t])) grew=true;
                if(grew) stall=0; else stall++;
            }
        }
        int dim=N-rank, expect=112-8*sz;
        total++; if(dim!=expect) bad++;
        printf("T=%3d |T|=%d deg=%d forms=%d rank=%d dim=%d expected=%d %s\n",T,sz,deg,N,rank,dim,expect, dim==expect?"ok":(dim>expect?"EXCESS":"BELOW"));
        fflush(stdout);
    }
    printf("characters checked: %d, mismatches: %d\n",total,bad);
    return 0;
}
