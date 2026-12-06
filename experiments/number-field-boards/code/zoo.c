/* zoo.c -- exhaustive search for 3x3 magic squares (m + iS + jD, i,j in {-1,0,1})
 * of nine distinct non-zero rational integers whose squarefree parts take at most
 * KMAX distinct values (KMAX = 4 by default).  Such a square, scaled, is a magic
 * square of nine distinct squares over a multiquadratic field of degree <= 2^(KMAX-1).
 *
 * With <= 4 classes some class holds >= 3 cells.  Two exhaustive modes:
 *   tri  : that class contains a NON-collinear triple T. Parametrise T by (x^2,y^2,z^2),
 *          1 <= x,y,z <= X  (covers every board whose T-cells are <= X^2 in absolute value).
 *   line : every 3-cell class is collinear (an AP line).  Parametrise the line as
 *          lambda*(x^2,y^2,z^2) with x^2+z^2=2y^2 and loop the transverse parameter mu;
 *          covers every such board with max |entry| <= N.
 * A cheap character sieve (Legendre symbols mod small primes + 2-adic signature) keeps
 * only parameter points whose 7-node compatibility graph (6 other cells + the class of T)
 * can be covered by <= KMAX-? cliques; survivors get an exact squarefree-part check.
 *
 * usage: zoo tri  X  nproc pid           (outputs survivors on stdout)
 *        zoo line N  nproc pid
 *        zoo brute N                      (direct enumeration, max |entry| <= N, for validation)
 * Output line: m S D  followed by the nine squarefree parts in cell order k=3(i+1)+(j+1).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef long long ll;
typedef __int128 i128;

static int KMAX = 4;
static int CI[9], CJ[9];

/* ---------- exact squarefree part ---------- */
static int primes[4000]; static int nprimes;
static void init_primes(void) {
    static char comp[40000]; nprimes = 0;
    for (int i = 2; i < 40000 && nprimes < 4000; i++) if (!comp[i]) {
        primes[nprimes++] = i; for (int j = 2*i; j < 40000; j += i) comp[j] = 1; }
}
static ll isqrt_ll(ll n) { if (n < 0) return -1; ll r = (ll)sqrtl((long double)n);
    while (r*r > n) r--; while ((r+1)*(r+1) <= n) r++; return r; }
/* squarefree part with sign; |n| < 2^62; trial division up to cube root */
static ll sfpart(ll n) {
    ll s = n < 0 ? -1 : 1; ll a = n < 0 ? -n : n; ll out = 1;
    for (int t = 0; t < nprimes; t++) { ll p = primes[t]; if (p*p*p > a) break;
        if (a % p == 0) { int e = 0; while (a % p == 0) { a /= p; e++; } if (e & 1) out *= p; } }
    if (a > 1) { ll r = isqrt_ll(a); if (r*r != a) out *= a; }
    return s * out;
}
static ll gcdll(ll a, ll b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { ll t = a % b; a = b; b = t; } return a; }

/* exact test: board (m,S,D) -> print if valid and <= KMAX classes */
static ll nfound = 0, ncalls = 0;
static void exact(ll m, ll S, ll D, const char *tag) { ncalls++;
    ll g = gcdll(gcdll(m, S), D); if (g == 0) return; m /= g; S /= g; D /= g;
    if (m < 0) { m = -m; S = -S; D = -D; } if (S < 0) S = -S; if (D < 0) D = -D; if (S > D) { ll t = S; S = D; D = t; }
    ll v[9];
    for (int k = 0; k < 9; k++) { v[k] = m + CI[k]*S + CJ[k]*D; if (v[k] == 0) return; }
    for (int a = 0; a < 9; a++) for (int b = a+1; b < 9; b++) if (v[a] == v[b]) return;
    ll s[9]; int ncl = 0; ll cl[9];
    for (int k = 0; k < 9; k++) { s[k] = sfpart(v[k]); int f = 0;
        for (int t = 0; t < ncl; t++) if (cl[t] == s[k]) { f = 1; break; }
        if (!f) { cl[ncl++] = s[k]; if (ncl > KMAX) return; } }
    nfound++;
    printf("%s %lld %lld %lld %d", tag, m, S, D, ncl);
    for (int k = 0; k < 9; k++) printf(" %lld", s[k]);
    printf("\n");
}

/* ---------- clique-cover table over 7 nodes (0..5 cells, 6 = class of T) ---------- */
static uint8_t *okt; /* okt[mask] = 1 if coverable by <= KMAX cliques */
static int pidx[7][7];
static void init_cover(void) {
    int e = 0;
    for (int a = 0; a < 6; a++) for (int b = a+1; b < 6; b++) { pidx[a][b] = pidx[b][a] = e++; }
    for (int k = 0; k < 6; k++) { pidx[k][6] = pidx[6][k] = 15 + k; }
    okt = calloc(1 << 21, 1);
    /* enumerate set partitions of 7 nodes via restricted growth strings */
    int rg[7];
    for (long code = 0; code < 823543; code++) { /* 7^7 */
        long c = code; int ok = 1, mx = -1;
        for (int i = 0; i < 7; i++) { rg[i] = c % 7; c /= 7; if (rg[i] > mx + 1) { ok = 0; break; } if (rg[i] > mx) mx = rg[i]; }
        if (!ok || mx + 1 > KMAX) continue;
        uint32_t R = 0;
        for (int a = 0; a < 7; a++) for (int b = a+1; b < 7; b++) if (rg[a] == rg[b]) R |= 1u << pidx[a][b];
        okt[R] = 1;
    }
    for (int bit = 0; bit < 21; bit++) for (uint32_t msk = 0; msk < (1u << 21); msk++)
        if ((msk >> bit) & 1) okt[msk] |= okt[msk ^ (1u << bit)];
}

/* ---------- character sieve ---------- */
#define NQ 11
static const int QS[NQ] = {3,5,7,11,13,17,19,23,29,31,37};
static int8_t leg[NQ][37];
static void init_leg(void) {
    for (int t = 0; t < NQ; t++) { int q = QS[t];
        for (int r = 0; r < q; r++) leg[t][r] = -1;
        leg[t][0] = 0; for (int r = 1; r < q; r++) leg[t][(r*r) % q] = 1; }
}
static inline int modq(ll a, int q) { ll r = a % q; return (int)(r < 0 ? r + q : r); }
/* compat mask given characters c[0..5] of cells and cT of the class of T */
static uint32_t chimask(const int *c, int cT) {
    uint32_t M = 0;
    for (int a = 0; a < 6; a++) { for (int b = a+1; b < 6; b++) if (c[a]*c[b] != -1) M |= 1u << pidx[a][b];
        if (c[a]*cT != -1) M |= 1u << pidx[a][6]; }
    return M;
}
/* 2-adic signature from n mod 128: returns code: -1 wildcard, else (vparity<<4)|(uknown<<3)|u */
static int sig2(int r) {
    if (r == 0) return -1;
    int v = __builtin_ctz(r);
    if (v <= 4) return ((v & 1) << 4) | 8 | ((r >> v) & 7);
    return (v & 1) << 4;
}
static int compat2(int s, int t) {
    if (s < 0 || t < 0) return 1;
    if ((s >> 4) != (t >> 4)) return 0;
    if ((s & 8) && (t & 8) && ((s & 7) != (t & 7))) return 0;
    return 1;
}
static uint32_t mask2(const int *sg, int sT) {
    uint32_t M = 0;
    for (int a = 0; a < 6; a++) { for (int b = a+1; b < 6; b++) if (compat2(sg[a], sg[b])) M |= 1u << pidx[a][b];
        if (compat2(sg[a], sT)) M |= 1u << pidx[a][6]; }
    return M;
}
static int sigT_of(ll c) { /* 2-adic signature of a (small) integer c, exact */
    ll a = c; int v = 0; if (a == 0) return -1; while ((a & 1) == 0) { a >>= 1; v++; }
    return ((v & 1) << 4) | 8 | (int)(a & 7);
}

/* ---------- symmetry & orbits ---------- */
static int sym(int k, int g) { int i = CI[k], j = CJ[k], t;
    if (g & 1) i = -i; if (g & 2) j = -j; if (g & 4) { t = i; i = j; j = t; }
    return 3*(i+1) + (j+1); }
static int collinear(int a, int b, int c) {
    return (CI[b]-CI[a])*(CJ[c]-CJ[a]) - (CJ[b]-CJ[a])*(CI[c]-CI[a]) == 0; }

/* ---------- mode tri ---------- */
static void run_tri(int X, int nproc, int pid) {
    int reps[84][3], nrep = 0; char seen[512] = {0};
    for (int a = 0; a < 9; a++) for (int b = a+1; b < 9; b++) for (int c = b+1; c < 9; c++) {
        if (collinear(a,b,c)) continue;
        int code = (1<<a)|(1<<b)|(1<<c); if (seen[code]) continue;
        for (int g = 0; g < 8; g++) seen[(1<<sym(a,g))|(1<<sym(b,g))|(1<<sym(c,g))] = 1;
        reps[nrep][0] = a; reps[nrep][1] = b; reps[nrep][2] = c; nrep++; }
    fprintf(stderr, "tri: %d non-collinear orbits\n", nrep);
    int olo = 0, ohi = nrep;
    if (getenv("ORBITS")) sscanf(getenv("ORBITS"), "%d,%d", &olo, &ohi);
    for (int o = olo; o < ohi && o < nrep; o++) {
        int T[3] = {reps[o][0], reps[o][1], reps[o][2]};
        ll A[3][3]; for (int r = 0; r < 3; r++) { A[r][0] = 1; A[r][1] = CI[T[r]]; A[r][2] = CJ[T[r]]; }
        ll adj[3][3]; /* adjugate: adj = det * A^-1 */
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
            int r1 = (c+1)%3, r2 = (c+2)%3, c1 = (r+1)%3, c2 = (r+2)%3;
            adj[r][c] = A[r1][c1]*A[r2][c2] - A[r1][c2]*A[r2][c1]; }
        ll det = A[0][0]*adj[0][0] + A[0][1]*adj[1][0] + A[0][2]*adj[2][0];
        int other[6], no = 0; for (int k = 0; k < 9; k++) if (k != T[0] && k != T[1] && k != T[2]) other[no++] = k;
        ll Cf[6][3];
        for (int t = 0; t < 6; t++) { int k = other[t]; ll rr[3] = {1, CI[k], CJ[k]};
            for (int c = 0; c < 3; c++) Cf[t][c] = rr[0]*adj[0][c] + rr[1]*adj[1][c] + rr[2]*adj[2][c]; }
        int cT[NQ]; for (int t = 0; t < NQ; t++) cT[t] = leg[t][modq(det, QS[t])];
        int sT = sigT_of(det);
        fprintf(stderr, "orbit %d: T={%d,%d,%d} det=%lld\n", o, T[0], T[1], T[2], det); fflush(stderr);
        /* pattern -> mask tables for each prime (depends on cT) */
        static uint32_t patm[NQ][729];
        for (int qi = 0; qi < NQ; qi++) for (int pat = 0; pat < 729; pat++) {
            int c[6], p = pat; for (int t = 0; t < 6; t++) { c[t] = p % 3 - 1; p /= 3; }
            patm[qi][pat] = chimask(c, cT[qi]); }
        static uint8_t c2[33][33]; /* 2-adic compat on codes 0..31, 32 = wildcard */
        for (int s = 0; s < 33; s++) for (int t = 0; t < 33; t++) c2[s][t] = compat2(s == 32 ? -1 : s, t == 32 ? -1 : t);
        int sTc = sT < 0 ? 32 : sT;
        uint32_t tab[NQ][37], tab2[64];
        /* grouped tables: G0 = 3*5*7 = 105, G1 = 11*13 = 143, G2 = 17*19 = 323, G3 = 23*29 = 667, G4 = 31*37 = 1147 */
        static const int GM[5] = {105, 143, 323, 667, 1147};
        static const int GA[5][3] = {{0,1,2},{3,4,-1},{5,6,-1},{7,8,-1},{9,10,-1}};
        static uint32_t gtab[5][1147];
        static int pow3[6] = {1,3,9,27,81,243};
        for (ll x = 1 + pid; x <= X; x += nproc) for (ll y = 1; y <= X; y++) {
            if (x == y) continue; /* equal triple cells */
            ll x2 = x*x, y2 = y*y;
            ll base[6]; for (int t = 0; t < 6; t++) base[t] = Cf[t][0]*x2 + Cf[t][1]*y2;
            for (int qi = 0; qi < NQ; qi++) { int q = QS[qi]; int bq[6], cq[6];
                for (int t = 0; t < 6; t++) { bq[t] = modq(base[t], q); cq[t] = modq(Cf[t][2], q); }
                for (int r = 0; r < q; r++) { int r2 = (r*r) % q, pat = 0;
                    for (int t = 0; t < 6; t++) pat += pow3[t] * (leg[qi][(bq[t] + cq[t]*r2) % q] + 1);
                    tab[qi][r] = patm[qi][pat]; } }
            for (int g = 0; g < 5; g++) { int Mg = GM[g];
                int c0 = 0, c1 = 0, c2i = 0; int q0 = QS[GA[g][0]], q1 = QS[GA[g][1]], q2 = GA[g][2] >= 0 ? QS[GA[g][2]] : 1;
                const uint32_t *t0 = tab[GA[g][0]], *t1 = tab[GA[g][1]], *t2 = GA[g][2] >= 0 ? tab[GA[g][2]] : NULL;
                for (int r = 0; r < Mg; r++) { uint32_t M = t0[c0] & t1[c1]; if (t2) M &= t2[c2i];
                    gtab[g][r] = M; if (++c0 == q0) c0 = 0; if (++c1 == q1) c1 = 0; if (++c2i == q2) c2i = 0; } }
            for (int r = 0; r < 64; r++) { int sg[6]; ll r2 = (ll)r*r; uint32_t M = 0;
                for (int t = 0; t < 6; t++) { int s = sig2((int)((base[t] + Cf[t][2]*r2) & 127)); sg[t] = s < 0 ? 32 : s; }
                for (int a = 0; a < 6; a++) { for (int b = a+1; b < 6; b++) if (c2[sg[a]][sg[b]]) M |= 1u << pidx[a][b];
                    if (c2[sg[a]][sTc]) M |= 1u << pidx[a][6]; }
                tab2[r] = M; }
            int cnt[5]; for (int g = 0; g < 5; g++) cnt[g] = 1;
            for (ll z = 1; z <= X; z++) {
                uint32_t M = tab2[z & 63];
                for (int g = 0; g < 5; g++) { M &= gtab[g][cnt[g]]; if (++cnt[g] == GM[g]) cnt[g] = 0; }
                if (okt[M] && z != x && z != y && gcdll(gcdll(x, y), z) == 1) {
                    ll X3[3] = {x2, y2, z*z};
                    ll mm = adj[0][0]*X3[0] + adj[0][1]*X3[1] + adj[0][2]*X3[2];
                    ll SS = adj[1][0]*X3[0] + adj[1][1]*X3[1] + adj[1][2]*X3[2];
                    ll DD = adj[2][0]*X3[0] + adj[2][1]*X3[1] + adj[2][2]*X3[2];
                    exact(mm, SS, DD, "tri");
                }
            }
        }
    }
}

/* ---------- mode line ---------- */
/* line types: 0 central axis (j=0), 1 outer axis (j=-1), 2 diagonal (i=j).
 * board(mu) = P + mu*Q, with (m,S,D) components. */
static void run_line(ll N, int nproc, int pid) {
    int lines[3][3] = {{1,4,7},{0,3,6},{0,4,8}}; /* cells in order i=-1,0,1 */
    /* primitive APs of squares x^2 + z^2 = 2 y^2, x<z, z^2 <= N */
    ll zmax = isqrt_ll(N);
    for (int L = 0; L < 3; L++) {
        int on[9] = {0}; for (int t = 0; t < 3; t++) on[lines[L][t]] = 1;
        int other[6], no = 0; for (int k = 0; k < 9; k++) if (!on[k]) other[no++] = k;
        ll job = 0;
        for (ll z = 1; z <= zmax; z += 2) for (ll x = 1; x < z; x += 2) {
            if (gcdll(x, z) != 1) continue; ll s = (x*x + z*z)/2, y = isqrt_ll(s); if (y*y != s) continue;
            for (ll lam = -(N / (z*z)); lam <= N / (z*z); lam++) {
                if (lam == 0) continue;
                if ((job++ % nproc) != pid) continue;
                ll P[3], Q[3], mulo, muhi;
                ll tau = lam * (z*z - x*x) / 2; /* step of the line */
                if (L == 0) { P[0] = lam*y*y; P[1] = tau; P[2] = 0; Q[0] = 0; Q[1] = 0; Q[2] = 1; mulo = 1; muhi = 2*N; }
                else if (L == 1) { P[0] = lam*y*y; P[1] = tau; P[2] = 0; Q[0] = 1; Q[1] = 0; Q[2] = 1; mulo = -2*N; muhi = 2*N; }
                else { P[0] = lam*y*y; P[1] = tau/2; P[2] = tau/2; Q[0] = 0; Q[1] = 1; Q[2] = -1; mulo = 1; muhi = N; }
                ll al[6], be[6];
                for (int t = 0; t < 6; t++) { int k = other[t];
                    al[t] = P[0] + CI[k]*P[1] + CJ[k]*P[2]; be[t] = Q[0] + CI[k]*Q[1] + CJ[k]*Q[2]; }
                /* restrict mu so that every other cell has |al+be*mu| <= N */
                for (int t = 0; t < 6; t++) { if (be[t] == 0) { if (llabs(al[t]) > N) { mulo = 1; muhi = 0; } continue; }
                    ll b = llabs(be[t]); ll lo, hi;
                    if (be[t] > 0) { lo = (-N - al[t]); hi = (N - al[t]); } else { lo = (al[t] - N); hi = (al[t] + N); }
                    /* mu in [lo/b, hi/b] */
                    ll l2 = lo >= 0 ? (lo + b - 1)/b : -((-lo)/b); ll h2 = hi >= 0 ? hi/b : -((-hi + b - 1)/b);
                    if (l2 > mulo) mulo = l2; if (h2 < muhi) muhi = h2; }
                if (mulo > muhi) continue;
                int cT[NQ]; for (int qi = 0; qi < NQ; qi++) cT[qi] = leg[qi][modq(lam, QS[qi])];
                int sT = sigT_of(lam);
                uint32_t tab[NQ][37], tab2[128];
                for (int qi = 0; qi < NQ; qi++) { int q = QS[qi];
                    for (int r = 0; r < q; r++) { int c[6];
                        for (int t = 0; t < 6; t++) c[t] = leg[qi][modq(al[t] + be[t]*r, q)];
                        tab[qi][r] = chimask(c, cT[qi]); } }
                for (int r = 0; r < 128; r++) { int sg[6];
                    for (int t = 0; t < 6; t++) sg[t] = sig2((int)((al[t] + be[t]*r) & 127));
                    tab2[r] = mask2(sg, sT); }
                int cnt[NQ]; for (int qi = 0; qi < NQ; qi++) cnt[qi] = modq(mulo, QS[qi]);
                for (ll mu = mulo; mu <= muhi; mu++) {
                    uint32_t M = tab2[mu & 127];
                    for (int qi = 0; qi < NQ; qi++) { M &= tab[qi][cnt[qi]]; if (++cnt[qi] == QS[qi]) cnt[qi] = 0; }
                    if (okt[M]) { ll a0 = P[0] + mu*Q[0], a1 = P[1] + mu*Q[1], a2 = P[2] + mu*Q[2];
                        if (gcdll(gcdll(a0, a1), a2) == 1) exact(a0, a1, a2, "line"); }
                }
            }
        }
        fprintf(stderr, "line type %d done (pid %d)\n", L, pid); fflush(stderr);
    }
}

/* ---------- mode brute ---------- */
static void run_brute(ll N) {
    for (ll m = 1; m <= N; m++) for (ll D = 2; D <= 2*N; D++) for (ll S = 1; S < D; S++) {
        if (m + S + D > N || S + D - m > N) break;
        exact(m, S, D, "brute");
    }
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IOLBF, 0); /* line-buffered: a killed run loses nothing already found */
    for (int k = 0; k < 9; k++) { CI[k] = k/3 - 1; CJ[k] = k%3 - 1; }
    init_primes(); init_leg();
    if (getenv("KMAX")) KMAX = atoi(getenv("KMAX"));
    init_cover();
    if (argc >= 3 && !strcmp(argv[1], "tri")) run_tri(atoi(argv[2]), argc > 3 ? atoi(argv[3]) : 1, argc > 4 ? atoi(argv[4]) : 0);
    else if (argc >= 3 && !strcmp(argv[1], "line")) run_line(atoll(argv[2]), argc > 3 ? atoi(argv[3]) : 1, argc > 4 ? atoi(argv[4]) : 0);
    else if (argc >= 3 && !strcmp(argv[1], "brute")) run_brute(atoll(argv[2]));
    else { fprintf(stderr, "usage\n"); return 1; }
    fprintf(stderr, "found %lld exact-calls %lld\n", nfound, ncalls);
    return 0;
}
