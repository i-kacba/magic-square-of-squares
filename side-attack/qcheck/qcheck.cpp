// Independent check of q = 0 on the 128-fold quasi-etale cover of the magic-square surface V.
//
// V in P^8: roots x_c, c = (i,j) in {-1,0,1}^2, x_c^2 = m + i a + j b.
// Eight progressions L = (x,w,y); g_L = 2w + x + y, div(g_L) = 2 Gamma_L,
// Gamma_L = V cap {x = y = -w}  (boards with step_L = 0 and that sign pattern on L).
// Characters of the cover <-> even subsets T of the eight lines;  pi_* O = sum_T O_V(D_T),
// D_T = sum_{L in T} Gamma_L - (|T|/2) H  (2-torsion Weil divisor class).
// For T nonempty: h^0(D_T) = 0, chi(O(D_T)) = 112 - 8|T|  (Riemann-Roch with -1/4 at each of the
// 32|T| nodes where D_T is not Cartier), h^2(D_T) = h^0(3H + D_T).  Hence
//      h^1(O(D_T)) = dim{ F of degree 3 + |T|/2 on V : F vanishes on Gamma_L for all L in T } - (112 - 8|T|).
// The program computes an upper bound for that dimension over F_p (forms vanishing at sampled
// points of the Gamma_L); by semicontinuity an equality with 112 - 8|T| proves h^1 = 0 in char 0.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <random>
#include <cstdint>
using namespace std;
typedef unsigned long long u64;
static const u64 P = 1000003ULL; // prime, 3 mod 4
static u64 pw(u64 b, u64 e){ u64 r=1; b%=P; while(e){ if(e&1) r=r*b%P; b=b*b%P; e>>=1;} return r; }
static bool issq(u64 n){ n%=P; return n==0 || pw(n,(P-1)/2)==1; }
static u64 sqrtp(u64 n){ return pw(n,(P+1)/4); }
int CI[9], CJ[9];
int LINES[8][3];
// direction of each line: step = da*a + db*b
int DA[8], DB[8];
int main(int argc, char** argv){
    int k=0; for(int i=-1;i<=1;i++) for(int j=-1;j<=1;j++){ CI[k]=i; CJ[k]=j; k++; }
    auto id=[&](int i,int j){ return (i+1)*3+(j+1); };
    int n=0;
    for(int i=-1;i<=1;i++){ LINES[n][0]=id(i,-1); LINES[n][1]=id(i,0); LINES[n][2]=id(i,1); DA[n]=0; DB[n]=1; n++; }
    for(int j=-1;j<=1;j++){ LINES[n][0]=id(-1,j); LINES[n][1]=id(0,j); LINES[n][2]=id(1,j); DA[n]=1; DB[n]=0; n++; }
    LINES[n][0]=id(-1,-1); LINES[n][1]=id(0,0); LINES[n][2]=id(1,1); DA[n]=1; DB[n]=1; n++;
    LINES[n][0]=id(-1,1); LINES[n][1]=id(0,0); LINES[n][2]=id(1,-1); DA[n]=1; DB[n]=-1; n++;
    mt19937_64 rng(12345);
    // base cells for the monomial basis: (0,0), (1,0), (0,1)
    int base[3]={id(0,0), id(1,0), id(0,1)};
    vector<int> others; for(int c=0;c<9;c++) if(c!=base[0]&&c!=base[1]&&c!=base[2]) others.push_back(c);
    int ptsPerLine = argc>1 ? atoi(argv[1]) : 1500;
    int bad=0, total=0;
    for(int T=0;T<256;T++){
        int sz=__builtin_popcount(T); if(sz%2) continue;
        int deg=3+sz/2;
        // monomial basis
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
        vector<vector<u64>> piv; vector<int> pivcol; // echelon rows
        int rank=0;
        auto addrow=[&](vector<u64>& row){
            for(size_t r=0;r<piv.size();r++){
                u64 f=row[pivcol[r]]; if(!f) continue;
                const vector<u64>& pr=piv[r];
                for(int c=pivcol[r];c<N;c++){ row[c]=(row[c]+ (P-f)*pr[c])%P; }
            }
            int c=0; while(c<N && row[c]==0) c++;
            if(c==N) return false;
            u64 inv=pw(row[c],P-2);
            for(int cc=c;cc<N;cc++) row[cc]=row[cc]*inv%P;
            // keep pivots sorted by column for the reduction loop to be valid: insert and re-reduce lazily
            piv.push_back(row); pivcol.push_back(c); rank++;
            return true;
        };
        for(int L=0;L<8;L++){
            if(!(T>>L&1)) continue;
            int got=0, stall=0;
            while(got<ptsPerLine && stall<200){
                // random degenerate board with step_L = 0
                u64 m=rng()%P, s=rng()%P; // a = s*alpha, b = s*beta with DA*a + DB*b = 0
                long long a,b;
                if(DA[L]==0){ a=s; b=0; } else if(DB[L]==0){ a=0; b=s; } else if(DB[L]==1){ a=s; b=(P-s)%P; } else { a=s; b=s; }
                u64 x[9]; bool ok=true;
                for(int c=0;c<9;c++){
                    long long v=((long long)m + CI[c]*a + CJ[c]*b)%(long long)P; if(v<0) v+=P;
                    if(v==0 || !issq(v)){ ok=false; break; }
                    x[c]=sqrtp(v);
                }
                if(!ok) continue;
                // canonical: equal values get equal roots (sqrtp is deterministic). signs:
                for(int c=0;c<9;c++) if(rng()&1) x[c]=(P-x[c])%P;
                // impose pattern (s,-s,s) on L
                u64 r=x[LINES[L][0]];
                // the three cells of L have the same value, so roots are +-r
                x[LINES[L][0]]=r; x[LINES[L][2]]=r; x[LINES[L][1]]=(P-r)%P;
                // sanity: g_L = 0
                if((2*x[LINES[L][1]]+x[LINES[L][0]]+x[LINES[L][2]])%P!=0){ fprintf(stderr,"bug\n"); return 1; }
                // power tables
                u64 pwt[9][12];
                for(int c=0;c<9;c++){ pwt[c][0]=1; for(int e=1;e<12;e++) pwt[c][e]=pwt[c][e-1]*x[c]%P; }
                vector<u64> row(N);
                for(int q=0;q<N;q++){ u64 v=1; for(int c=0;c<9;c++) if(mons[q][c]) v=v*pwt[c][mons[q][c]]%P; row[q]=v; }
                got++;
                // full reduction against all pivots requires pivots ordered arbitrarily: repeat until stable
                bool changed=true; 
                // simple approach: reduce twice (pivot rows are not mutually reduced)
                vector<u64> rr=row;
                for(int pass=0;pass<3;pass++){
                    for(size_t r2=0;r2<piv.size();r2++){
                        u64 f=rr[pivcol[r2]]; if(!f) continue;
                        const vector<u64>& pr=piv[r2];
                        for(int c=0;c<N;c++){ if(pr[c]) rr[c]=(rr[c]+(P-f)*pr[c])%P; }
                    }
                }
                (void)changed;
                int c=0; while(c<N && rr[c]==0) c++;
                if(c==N){ stall++; continue; }
                stall=0;
                u64 inv=pw(rr[c],P-2);
                for(int cc=0;cc<N;cc++) rr[cc]=rr[cc]*inv%P;
                // eliminate column c from existing pivots to keep reduced echelon form
                for(size_t r2=0;r2<piv.size();r2++){
                    u64 f=piv[r2][c]; if(!f) continue;
                    for(int cc=0;cc<N;cc++){ if(rr[cc]) piv[r2][cc]=(piv[r2][cc]+(P-f)*rr[cc])%P; }
                }
                piv.push_back(rr); pivcol.push_back(c); rank++;
            }
        }
        int dim=N-rank; int expect=112-8*sz;
        total++;
        if(dim!=expect) bad++;
        printf("T=%3d |T|=%d deg=%d forms=%d rank=%d dim=%d expected=%d %s\n",T,sz,deg,N,rank,dim,expect, dim==expect?"ok":(dim>expect?"EXCESS (h1>0 or too few points)":"BELOW (error)"));
        fflush(stdout);
    }
    printf("characters checked: %d, mismatches: %d\n",total,bad);
    return 0;
}
