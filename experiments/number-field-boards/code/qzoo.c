/* qzoo.c -- magic squares m + iS + jD with (m:S:D) in P^2(F), F = Q(sqrt d), NOT proportional to a
 * rational triple, at least MINSQ (default 7) of whose nine entries are squares in F.
 * Three non-collinear cells T are taken to be x^2, y^2, z^2 with x, y, z in Z[sqrt d],
 * coefficients bounded by B (one sign per root).  Covers every such board in which some
 * non-collinear triple of F-square cells has roots (up to a common F-multiple) of this shape.
 * usage: qzoo d B [MINSQ] [nproc pid]
 * output: d m1 m2 S1 S2 D1 D2 nsq  (m = m1 + m2 sqrt d, ...), entries as given (not normalised)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef long long ll;
typedef __int128 i128;
static ll d;
static int CI[9], CJ[9];
static uint8_t q64[64], q63[63], q65[65], q11[11];
static void initq(void) { for (int i = 0; i < 64; i++) q64[(i*i)%64] = 1; for (int i = 0; i < 63; i++) q63[(i*i)%63] = 1;
    for (int i = 0; i < 65; i++) q65[(i*i)%65] = 1; for (int i = 0; i < 11; i++) q11[(i*i)%11] = 1; }
static int issq128(i128 n, i128 *r) {
    if (n < 0) return 0; if (n == 0) { if (r) *r = 0; return 1; }
    ll lo = (ll)(n % 45045); /* 45045 = 5*7*9*11*13 */
    if (!q64[(int)(n & 63)]) return 0;
    if (!q63[(int)(n % 63)] || !q65[(int)(n % 65)] || !q11[(int)(n % 11)]) return 0;
    (void)lo;
    long double s = sqrtl((long double)n); i128 t = (i128)s;
    while (t*t > n) t--; while ((t+1)*(t+1) <= n) t++;
    if (t*t == n) { if (r) *r = t; return 1; } return 0;
}
/* is a + b sqrt d a square in F? (a, b integers) */
static int issqF(ll a, ll b) {
    if (b == 0) { if (a == 0) return 0; i128 r; if (issq128(a, &r)) return 1; if (a % d == 0 && issq128(a / d, &r)) return 1; return 0; }
    i128 N = (i128)a*a - (i128)d*b*b, n;
    if (!issq128(N, &n)) return 0;
    for (int s = -1; s <= 1; s += 2) { i128 t = 2*((i128)a + s*n); if (t > 0 && issq128(t, NULL)) return 1; }
    return 0;
}
static int collinear(int a, int b, int c) { return (CI[b]-CI[a])*(CJ[c]-CJ[a]) - (CJ[b]-CJ[a])*(CI[c]-CI[a]) == 0; }
static int sym(int k, int g) { int i = CI[k], j = CJ[k], t; if (g & 1) i = -i; if (g & 2) j = -j; if (g & 4) { t = i; i = j; j = t; } return 3*(i+1)+(j+1); }

int main(int argc, char **argv) {
    for (int k = 0; k < 9; k++) { CI[k] = k/3 - 1; CJ[k] = k%3 - 1; }
    initq();
    d = atoll(argv[1]); int B = atoi(argv[2]); int MINSQ = argc > 3 ? atoi(argv[3]) : 7;
    int nproc = argc > 4 ? atoi(argv[4]) : 1, pid = argc > 5 ? atoi(argv[5]) : 0;
    /* roots: (a,b) with a>0, or a==0 && b>0 */
    int nr = 0; ll (*R)[2] = malloc(sizeof(ll[2]) * (2*B+1)*(2*B+1));
    ll (*SQ)[2] = malloc(sizeof(ll[2]) * (2*B+1)*(2*B+1));
    for (int a = 0; a <= B; a++) for (int b = -B; b <= B; b++) { if (a == 0 && b <= 0) continue;
        R[nr][0] = a; R[nr][1] = b; SQ[nr][0] = (ll)a*a + d*(ll)b*b; SQ[nr][1] = 2LL*a*b; nr++; }
    int reps[84][3], nrep = 0; char seen[512] = {0};
    for (int a = 0; a < 9; a++) for (int b = a+1; b < 9; b++) for (int c = b+1; c < 9; c++) {
        if (collinear(a,b,c)) continue; int code = (1<<a)|(1<<b)|(1<<c); if (seen[code]) continue;
        for (int g = 0; g < 8; g++) seen[(1<<sym(a,g))|(1<<sym(b,g))|(1<<sym(c,g))] = 1;
        reps[nrep][0] = a; reps[nrep][1] = b; reps[nrep][2] = c; nrep++; }
    ll found = 0;
    for (int o = 0; o < nrep; o++) {
        int *T = reps[o]; ll A[3][3], adj[3][3];
        for (int r = 0; r < 3; r++) { A[r][0] = 1; A[r][1] = CI[T[r]]; A[r][2] = CJ[T[r]]; }
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) { int r1 = (c+1)%3, r2 = (c+2)%3, c1 = (r+1)%3, c2 = (r+2)%3;
            adj[r][c] = A[r1][c1]*A[r2][c2] - A[r1][c2]*A[r2][c1]; }
        int other[6], no = 0; for (int k = 0; k < 9; k++) if (k != T[0] && k != T[1] && k != T[2]) other[no++] = k;
        ll Cf[6][3];
        ll det = A[0][0]*adj[0][0] + A[0][1]*adj[1][0] + A[0][2]*adj[2][0];
        /* cells are det * (true cell); the triple cells are det*x^2, so test det*cell for F-squareness */
        for (int t = 0; t < 6; t++) { int k = other[t]; ll rr[3] = {1, CI[k], CJ[k]};
            for (int c = 0; c < 3; c++) Cf[t][c] = det * (rr[0]*adj[0][c] + rr[1]*adj[1][c] + rr[2]*adj[2][c]); }
        for (int ix = pid; ix < nr; ix += nproc) for (int iy = 0; iy < nr; iy++) {
            if (iy == ix) continue;
            ll b0[6][2]; for (int t = 0; t < 6; t++) { b0[t][0] = Cf[t][0]*SQ[ix][0] + Cf[t][1]*SQ[iy][0]; b0[t][1] = Cf[t][0]*SQ[ix][1] + Cf[t][1]*SQ[iy][1]; }
            for (int iz = 0; iz < nr; iz++) {
                if (iz == ix || iz == iy) continue;
                int nsq = 3, fail = 0; int need_fail = 6 - (MINSQ - 3) + 1; /* failures allowed: 6-(MINSQ-3) */
                for (int t = 0; t < 6; t++) {
                    ll a = b0[t][0] + Cf[t][2]*SQ[iz][0], b = b0[t][1] + Cf[t][2]*SQ[iz][1];
                    if (issqF(a, b)) nsq++; else if (++fail >= need_fail) break;
                }
                if (nsq < MINSQ) continue;
                /* board */
                ll X[3][2] = {{SQ[ix][0], SQ[ix][1]}, {SQ[iy][0], SQ[iy][1]}, {SQ[iz][0], SQ[iz][1]}};
                ll P[3][2];
                for (int r = 0; r < 3; r++) for (int u = 0; u < 2; u++) P[r][u] = adj[r][0]*X[0][u] + adj[r][1]*X[1][u] + adj[r][2]*X[2][u];
                /* proportional to a rational triple?  cross product of rational and irrational parts */
                ll c0 = P[1][0]*P[2][1] - P[2][0]*P[1][1], c1 = P[2][0]*P[0][1] - P[0][0]*P[2][1], c2 = P[0][0]*P[1][1] - P[1][0]*P[0][1];
                if (c0 == 0 && c1 == 0 && c2 == 0) continue;
                /* distinct, non-zero cells */
                ll cell[9][2]; int bad = 0;
                for (int k = 0; k < 9; k++) { cell[k][0] = P[0][0] + CI[k]*P[1][0] + CJ[k]*P[2][0]; cell[k][1] = P[0][1] + CI[k]*P[1][1] + CJ[k]*P[2][1];
                    if (cell[k][0] == 0 && cell[k][1] == 0) bad = 1; }
                for (int a = 0; a < 9 && !bad; a++) for (int b = a+1; b < 9; b++) if (cell[a][0] == cell[b][0] && cell[a][1] == cell[b][1]) { bad = 1; break; }
                if (bad) continue;
                found++;
                printf("%lld %lld %lld %lld %lld %lld %lld %d\n", d, P[0][0], P[0][1], P[1][0], P[1][1], P[2][0], P[2][1], nsq);
            }
        }
    }
    fprintf(stderr, "d=%lld B=%d found %lld\n", d, B, found);
    return 0;
}
