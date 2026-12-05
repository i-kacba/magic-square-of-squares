/* jets.c -- jet-rank profile of degree-D forms at the trivial lift p of the
 * magic-square-of-squares surface V and its quasi-etale covers.
 *
 * Chart m = 1, local parameters (u,v) = (a/m, b/m); V -> P^2 and all covers
 * are etale at p, so (u,v) are local parameters on every model.
 * Coordinates (sections of L), as power series in (u,v), all-plus branch:
 *   roots z_ij = sqrt(1 + i u + j v)                          (9)
 *   for a selected line set S (8 progressions L, midpoint w, ends x,y):
 *     g_L = 2w+x+y, h_L = 2w-x-y, b_L = x-y, g_L h_L = b_L^2,
 *     u_L = sqrt(g_L) (=2 at p), v_L = b_L/u_L  (weight-one spin variables)
 *   model B (normal weighted model, second Veronese):
 *     for L<M in S: u_L u_M, u_L v_M, v_L u_M, v_L v_M      (4 |S|(|S|-1)/2)
 *   model A (radical model of detcover): for L in S\{L0}: u_L u_L0 = sqrt(g_L g_L0)
 * V_D = span of products of D coordinates.  We sample random elements of V_D
 * (products of D random linear forms from a pool), split them by the Klein
 * group (u,v)->(+-u,+-v) (parity classes chi=(rho,sigma) of monomials), and
 * encode the order-t jet of the chi-part by its values on k+1 lines
 * (u,v)=(lam_r s, s), k=(t-rho-sigma)/2 (exact: Vandermonde in lam_r^2).
 * Forward Gaussian elimination mod P (columns by increasing jet degree) gives
 * the number of pivots per degree = jet-rank profile; the largest pivot degree
 * is nu(D) for the block.  Extra (non-pivot) columns hold the restriction to
 * the degenerate lines a=0, b=0, a=b, a=2b, 2a=b (base-locus test).
 *
 * Two-point variant of jets.c: columns for F and for F o delta_A (spins flipped on the lines of FLIPMASK).
 * usage: jets2p MODEL SMASK L0 D T NRAND NPOOL PRIME SEED BLOCKS TT NTHREADS FLIPMASK
 *   MODEL A|B, SMASK bitmask of selected lines (0 = V itself),
 *   lines: 0,1,2 rows j=-1,0,1; 3,4,5 columns i=-1,0,1; 6 diag; 7 antidiag
 *   BLOCKS: string of chars from "0123" = (rho,sigma) in {00,11,10,01}
 *   TT: truncation order for the degenerate-line test series
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

typedef uint64_t u64;
typedef uint32_t u32;
static u64 P;
static double PD, PINV;

static u64 mulm(u64 a, u64 b) { return (a * b) % P; }
static u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static u64 invm(u64 a) { return powm(a, P - 2); }

static u64 rs;
static u64 rnd(void) { u64 z = (rs += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }

/* truncated univariate series of length n (orders 0..n-1) */
static void smul(const u32 *a, const u32 *b, u32 *c, int n) {
  for (int t = 0; t < n; t++) { u64 s = 0; for (int k = 0; k <= t; k++) s += (u64)a[k] * b[t - k]; c[t] = (u32)(s % P); }
}
static void ssqrt1(const u32 *f, u32 *s, int n) { /* f[0]=1 */
  u64 inv2 = invm(2); s[0] = 1;
  for (int m = 1; m < n; m++) { u64 acc = 0; for (int k = 1; k < m; k++) acc += (u64)s[k] * s[m - k]; acc %= P;
    s[m] = (u32)mulm((f[m] + P - acc) % P, inv2); }
}
static void sdiv(const u32 *b, const u32 *u, u32 *q, int n) {
  u64 iu = invm(u[0]);
  for (int m = 0; m < n; m++) { u64 acc = 0; for (int k = 1; k <= m; k++) acc += (u64)u[k] * q[m - k]; acc %= P;
    q[m] = (u32)mulm((b[m] + P - acc) % P, iu); }
}

static int MID[8], EX[8], EY[8];
static int ridx(int i, int j) { return (i + 1) * 3 + (j + 1); }
static void setup_lines(void) {
  for (int j = -1; j <= 1; j++) { int L = j + 1; MID[L] = ridx(0, j); EX[L] = ridx(-1, j); EY[L] = ridx(1, j); }
  for (int i = -1; i <= 1; i++) { int L = 3 + i + 1; MID[L] = ridx(i, 0); EX[L] = ridx(i, -1); EY[L] = ridx(i, 1); }
  MID[6] = ridx(0, 0); EX[6] = ridx(-1, -1); EY[6] = ridx(1, 1);
  MID[7] = ridx(0, 0); EX[7] = ridx(-1, 1); EY[7] = ridx(1, -1);
}

static char MODEL; static int SMASK, L0, NC;

/* coordinates along the line (u,v) = (lam s, mu s); out: NC series of length n */
static void coords_line(u64 lam, u64 mu, int n, u32 *out) {
  u32 *root = calloc((size_t)9 * n, 4), *f = calloc(n, 4);
  for (int i = -1; i <= 1; i++) for (int j = -1; j <= 1; j++) {
    memset(f, 0, 4 * (size_t)n); f[0] = 1;
    if (n > 1) f[1] = (u32)(((i + 3) * lam % P + P * 3 - 3 * lam % P + (j + 3) * mu % P + P * 3 - 3 * mu % P) % P);
    ssqrt1(f, root + (size_t)ridx(i, j) * n, n);
  }
  int c = 0;
  for (int k = 0; k < 9; k++) memcpy(out + (size_t)(c++) * n, root + (size_t)k * n, 4 * (size_t)n);
  if (SMASK) {
    u32 *uu = calloc((size_t)8 * n, 4), *vv = calloc((size_t)8 * n, 4), *g = calloc(n, 4), *b = calloc(n, 4), *tmp = calloc(n, 4);
    u64 inv4 = invm(4);
    for (int L = 0; L < 8; L++) if (SMASK >> L & 1) {
      u32 *w = root + (size_t)MID[L] * n, *x = root + (size_t)EX[L] * n, *y = root + (size_t)EY[L] * n;
      for (int t = 0; t < n; t++) { g[t] = (u32)((2 * (u64)w[t] + x[t] + y[t]) % P * inv4 % P); b[t] = (u32)(((u64)x[t] + P - y[t]) % P); }
      ssqrt1(g, tmp, n); /* sqrt(g/4) */
      for (int t = 0; t < n; t++) uu[(size_t)L * n + t] = (u32)(2 * (u64)tmp[t] % P);
      sdiv(b, uu + (size_t)L * n, vv + (size_t)L * n, n);
    }
    if (MODEL == 'B') {
      for (int L = 0; L < 8; L++) for (int M = L + 1; M < 8; M++) if ((SMASK >> L & 1) && (SMASK >> M & 1)) {
        smul(uu + (size_t)L * n, uu + (size_t)M * n, out + (size_t)(c++) * n, n);
        smul(uu + (size_t)L * n, vv + (size_t)M * n, out + (size_t)(c++) * n, n);
        smul(vv + (size_t)L * n, uu + (size_t)M * n, out + (size_t)(c++) * n, n);
        smul(vv + (size_t)L * n, vv + (size_t)M * n, out + (size_t)(c++) * n, n);
      }
    } else {
      for (int L = 0; L < 8; L++) if ((SMASK >> L & 1) && L != L0)
        smul(uu + (size_t)L * n, uu + (size_t)L0 * n, out + (size_t)(c++) * n, n);
    }
    free(uu); free(vv); free(g); free(b); free(tmp);
  }
  if (c != NC) { fprintf(stderr, "NC mismatch %d %d\n", c, NC); exit(1); }
  free(root); free(f);
}

/* ---------- global run parameters ---------- */
static int D, T, NRAND, NPOOL, TT, NTH, NB;
static int blk_rho[4], blk_sig[4];
static int NLP;           /* number of line pairs = T/2+1 */
static int NTL = 8;       /* test lines */
static u64 *lam;
static u32 *R;            /* NPOOL x NC random coefficients */
static u32 *pool, *pool2; /* [line][NPOOL][n] ; pool2 = flipped (F o delta_A) */
static int FLIP; static int *EPS;
static size_t *pool_off;  /* offset per line */
static int *line_len;
static int NLINES;
static int *eidx;         /* NRAND x D pool indices */
static int CJ[4], CT[4], NCOL[4];
static u32 **Mat;         /* per block: NRAND x NCOL */
static int *joff[4];      /* column offset of degree t (jets) */
static int *toff[4];      /* test column offset of degree t */
static const int tdir[8][2] = {{0, 1}, {0, 1}, {1, 0}, {-1, 0}, {1, 1}, {-1, 1}, {2, 1}, {-2, 1}};
/* test directions: 0:a=0 (u=0)  1:b=0  2:a=b  3:a=2b ; we add 2a=b by symmetry below */
static const int tdir2[2][2] = {{1, 2}, {-1, 2}};
#define NTD 5

static void make_pool_line(int li, u64 la, u64 mu, int n) {
  u32 *co = malloc((size_t)NC * n * 4);
  coords_line(la, mu, n, co);
  u32 *pl = pool + pool_off[li];
  for (int q = 0; q < NPOOL; q++) for (int t = 0; t < n; t++) {
    u64 s = 0; for (int i = 0; i < NC; i++) { s += (u64)R[(size_t)q * NC + i] * co[(size_t)i * n + t]; if ((i & 1023) == 1023) s %= P; }
    pl[(size_t)q * n + t] = (u32)(s % P);
    u64 s2 = 0; for (int i = 0; i < NC; i++) { u64 c = R[(size_t)q * NC + i]; if (EPS[i] < 0 && c) c = P - c; s2 += c * co[(size_t)i * n + t]; }
    pool2[pool_off[li] + (size_t)q * n + t] = (u32)(s2 % P);
  }
  free(co);
}

typedef struct { int lo, hi; } rng_t;
static int next_line_job; static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static u64 line_la[4096], line_mu[4096];
static void *pool_worker(void *arg) {
  (void)arg;
  for (;;) { pthread_mutex_lock(&mtx); int li = next_line_job++; pthread_mutex_unlock(&mtx);
    if (li >= NLINES) break; make_pool_line(li, line_la[li], line_mu[li], line_len[li]); }
  return NULL;
}

static void elem_series_p(u32 *base, int k, int li, u32 *out, u32 *tmp) {
  int n = line_len[li]; u32 *pl = base + pool_off[li];
  memcpy(out, pl + (size_t)eidx[(size_t)k * D] * n, 4 * (size_t)n);
  for (int d = 1; d < D; d++) { smul(out, pl + (size_t)eidx[(size_t)k * D + d] * n, tmp, n); memcpy(out, tmp, 4 * (size_t)n); }
}

static void *gen_worker(void *arg) {
  rng_t *rg = arg; int nmax = (T > TT ? T : TT) + 1;
  u32 *e1 = malloc(4 * (size_t)nmax), *e2 = malloc(4 * (size_t)nmax), *tmp = malloc(4 * (size_t)nmax);
  u32 *ts = malloc(4 * (size_t)nmax * 10); u32 *f1 = malloc(4 * (size_t)nmax), *f2 = malloc(4 * (size_t)nmax);
  for (int k = rg->lo; k < rg->hi; k++) {
    for (int r = 0; r < NLP; r++) {
      elem_series_p(pool, k, 2 * r, e1, tmp); elem_series_p(pool, k, 2 * r + 1, e2, tmp);
      elem_series_p(pool2, k, 2 * r, f1, tmp); elem_series_p(pool2, k, 2 * r + 1, f2, tmp);
      for (int b = 0; b < NB; b++) {
        int rho = blk_rho[b], sig = blk_sig[b]; u32 *row = Mat[b] + (size_t)k * NCOL[b];
        for (int t = 2 * r + rho + sig; t <= T; t += 2) {
          u64 val = rho ? ((u64)e1[t] + P - e2[t]) % P : ((u64)e1[t] + e2[t]) % P;
          row[joff[b][t] + r] = (u32)val;
          u64 val2 = rho ? ((u64)f1[t] + P - f2[t]) % P : ((u64)f1[t] + f2[t]) % P;
          row[joff[b][t] + (t - rho - sig) / 2 + 1 + r] = (u32)val2;
        }
      }
    }
    /* test lines */
    for (int tl = 0; tl < 10; tl++) elem_series_p(pool, k, 2 * NLP + tl, ts + (size_t)tl * (TT + 1), tmp);
    for (int b = 0; b < NB; b++) {
      int rho = blk_rho[b], sig = blk_sig[b]; u32 *row = Mat[b] + (size_t)k * NCOL[b] + CJ[b];
      int ntp = 0; for (int t = rho + sig; t <= TT; t += 2) ntp++;
      for (int dd = 0; dd < NTD; dd++) {
        u32 *A = ts + (size_t)(2 * dd) * (TT + 1), *Bm = ts + (size_t)(2 * dd + 1) * (TT + 1);
        int q = 0;
        for (int t = rho + sig; t <= TT; t += 2, q++) {
          u64 val = rho ? ((u64)A[t] + P - Bm[t]) % P : ((u64)A[t] + Bm[t]) % P;
          row[(size_t)dd * ntp + q] = (u32)val;
        }
      }
    }
  }
  free(e1); free(e2); free(tmp); free(ts); free(f1); free(f2);
  return NULL;
}

/* ---------- elimination ---------- */
static inline double redd(double a) { double q = floor(a * PINV); double r = a - q * PD; if (r < 0) r += PD; if (r >= PD) r -= PD; return r; }

typedef struct { int b; int rank; int *pivcol; int nhidden; } elim_res;
static elim_res RES[4];

static void *elim_worker(void *arg) {
  int b = (int)(intptr_t)arg; int nr = NRAND, nc = NCOL[b];
  u32 **row = malloc(sizeof(u32 *) * nr);
  for (int i = 0; i < nr; i++) row[i] = Mat[b] + (size_t)i * nc;
  int *pivcol = malloc(sizeof(int) * nr); int rank = 0;
  for (int c = 0; c < CJ[b] && rank < nr; c++) {
    int piv = -1; for (int i = rank; i < nr; i++) if (row[i][c]) { piv = i; break; }
    if (piv < 0) continue;
    u32 *t = row[piv]; row[piv] = row[rank]; row[rank] = t;
    u32 *pr = row[rank]; u64 iv = invm(pr[c]);
    for (int j = c; j < nc; j++) pr[j] = (u32)mulm(pr[j], iv);
    for (int i = rank + 1; i < nr; i++) {
      u32 *ri = row[i]; u32 f = ri[c]; if (!f) continue;
      double fd = (double)(P - f);
      for (int j = c; j < nc; j++) { double a = (double)ri[j] + fd * (double)pr[j]; ri[j] = (u32)redd(a); }
    }
    pivcol[rank++] = c;
  }
  int nh = 0;
  for (int i = rank; i < nr; i++) { int nz = 0; for (int j = CJ[b]; j < nc; j++) if (row[i][j]) { nz = 1; break; } nh += nz; }
  /* reorder Mat pointers so that rows 0..rank-1 are the echelon rows */
  RES[b].b = b; RES[b].rank = rank; RES[b].pivcol = pivcol; RES[b].nhidden = nh;
  /* store echelon row pointers for later test-order reading */
  u32 **keep = malloc(sizeof(u32 *) * nr); memcpy(keep, row, sizeof(u32 *) * nr);
  free(row);
  /* test orders for each pivot row */
  int ntp = 0; int rho = blk_rho[b], sig = blk_sig[b]; for (int t = rho + sig; t <= TT; t += 2) ntp++;
  char fn[64]; sprintf(fn, "block%d%d.rows", rho, sig);
  FILE *fo = fopen(fn, "w");
  for (int i = 0; i < rank; i++) {
    int c = pivcol[i]; int deg = -1;
    for (int t = 0; t <= T; t++) if (((t - rho - sig) & 1) == 0 && t >= rho + sig && joff[b][t] <= c) deg = t;
    fprintf(fo, "%d", deg);
    for (int dd = 0; dd < NTD; dd++) {
      int ord = -1; u32 *tp = keep[i] + CJ[b] + (size_t)dd * ntp;
      for (int q = 0; q < ntp; q++) if (tp[q]) { ord = rho + sig + 2 * q; break; }
      fprintf(fo, " %d", ord);
    }
    fprintf(fo, "\n");
  }
  fclose(fo); free(keep);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 14) { fprintf(stderr, "usage: jets2p MODEL SMASK L0 D T NRAND NPOOL PRIME SEED BLOCKS TT NTHREADS FLIPMASK\n"); return 1; }
  MODEL = argv[1][0]; SMASK = atoi(argv[2]); L0 = atoi(argv[3]); D = atoi(argv[4]); T = atoi(argv[5]);
  NRAND = atoi(argv[6]); NPOOL = atoi(argv[7]); P = strtoull(argv[8], 0, 10); rs = strtoull(argv[9], 0, 10);
  const char *bl = argv[10]; TT = atoi(argv[11]); NTH = atoi(argv[12]);
  PD = (double)P; PINV = 1.0 / PD; FLIP = atoi(argv[13]);
  if (P >= (1ULL << 26)) { fprintf(stderr, "prime too large\n"); return 1; }
  setup_lines();
  int ns = __builtin_popcount(SMASK);
  NC = 9 + (SMASK ? (MODEL == 'B' ? 4 * ns * (ns - 1) / 2 : ns - 1) : 0);
  if (D == 1) NPOOL = NRAND;
  EPS = malloc(sizeof(int) * NC); for (int i = 0; i < NC; i++) EPS[i] = 1;
  if (MODEL == 'B') { int c = 9; for (int L = 0; L < 8; L++) for (int M = L + 1; M < 8; M++) if ((SMASK >> L & 1) && (SMASK >> M & 1)) {
      int sg = (((FLIP >> L) ^ (FLIP >> M)) & 1) ? -1 : 1; for (int q = 0; q < 4; q++) EPS[c++] = sg; } }
  NB = (int)strlen(bl);
  for (int b = 0; b < NB; b++) { int c = bl[b] - '0'; int rr[4] = {0, 1, 1, 0}, ss[4] = {0, 1, 0, 1}; blk_rho[b] = rr[c]; blk_sig[b] = ss[c]; }
  NLP = T / 2 + 1; NLINES = 2 * NLP + 10;
  lam = malloc(sizeof(u64) * NLP);
  /* distinct nonzero lam with distinct squares */
  for (int r = 0; r < NLP; r++) { for (;;) { u64 x = rnd() % P; if (!x) continue; u64 x2 = mulm(x, x); int ok = 1;
      for (int s = 0; s < r; s++) if (mulm(lam[s], lam[s]) == x2) { ok = 0; break; } if (ok) { lam[r] = x; break; } } }
  line_len = malloc(sizeof(int) * NLINES); pool_off = malloc(sizeof(size_t) * NLINES);
  size_t off = 0;
  for (int r = 0; r < NLP; r++) { line_la[2 * r] = lam[r]; line_mu[2 * r] = 1; line_la[2 * r + 1] = P - lam[r]; line_mu[2 * r + 1] = 1; }
  for (int tl = 0; tl < 8; tl++) { line_la[2 * NLP + tl] = (u64)((tdir[tl][0] + (long)P) % (long)P); line_mu[2 * NLP + tl] = (u64)tdir[tl][1]; }
  for (int tl = 0; tl < 2; tl++) { line_la[2 * NLP + 8 + tl] = (u64)((tdir2[tl][0] + (long)P) % (long)P); line_mu[2 * NLP + 8 + tl] = (u64)tdir2[tl][1]; }
  for (int li = 0; li < NLINES; li++) { line_len[li] = (li < 2 * NLP) ? T + 1 : TT + 1; pool_off[li] = off; off += (size_t)NPOOL * line_len[li]; }
  pool = malloc(off * 4); pool2 = malloc(off * 4);
  R = malloc((size_t)NPOOL * NC * 4);
  for (size_t i = 0; i < (size_t)NPOOL * NC; i++) R[i] = (u32)(rnd() % P);
  eidx = malloc(sizeof(int) * (size_t)NRAND * D);
  for (int k = 0; k < NRAND; k++) for (int d = 0; d < D; d++) eidx[(size_t)k * D + d] = (D == 1) ? k : (int)(rnd() % NPOOL);
  /* columns */
  for (int b = 0; b < NB; b++) {
    int rho = blk_rho[b], sig = blk_sig[b];
    joff[b] = malloc(sizeof(int) * (T + 2)); int c = 0;
    for (int t = 0; t <= T; t++) { joff[b][t] = c; if (t >= rho + sig && ((t - rho - sig) & 1) == 0) c += 2 * ((t - rho - sig) / 2 + 1); }
    CJ[b] = c; int ntp = 0; for (int t = rho + sig; t <= TT; t += 2) ntp++;
    CT[b] = NTD * ntp; NCOL[b] = CJ[b] + CT[b];
  }
  Mat = malloc(sizeof(u32 *) * NB);
  size_t tot = 0;
  for (int b = 0; b < NB; b++) { Mat[b] = calloc((size_t)NRAND * NCOL[b], 4); tot += (size_t)NRAND * NCOL[b] * 4; if (!Mat[b]) { fprintf(stderr, "oom\n"); return 1; } }
  fprintf(stderr, "model %c S=%d L0=%d NC=%d D=%d T=%d NRAND=%d NPOOL=%d P=%llu blocks=%s TT=%d; matrix MB=%zu pool MB=%zu\n",
          MODEL, SMASK, L0, NC, D, T, NRAND, NPOOL, (unsigned long long)P, bl, TT, tot >> 20, (off * 4) >> 20);
  pthread_t th[64];
  next_line_job = 0;
  for (int i = 0; i < NTH; i++) pthread_create(&th[i], 0, pool_worker, 0);
  for (int i = 0; i < NTH; i++) pthread_join(th[i], 0);
  fprintf(stderr, "pool done\n");
  rng_t rg[64];
  for (int i = 0; i < NTH; i++) { rg[i].lo = (int)((long)NRAND * i / NTH); rg[i].hi = (int)((long)NRAND * (i + 1) / NTH); pthread_create(&th[i], 0, gen_worker, &rg[i]); }
  for (int i = 0; i < NTH; i++) pthread_join(th[i], 0);
  fprintf(stderr, "generation done\n");
  free(pool); free(pool2);
  /* eliminate blocks, NTH at a time */
  for (int b0 = 0; b0 < NB; b0 += NTH) {
    int b1 = b0 + NTH < NB ? b0 + NTH : NB;
    for (int b = b0; b < b1; b++) pthread_create(&th[b - b0], 0, elim_worker, (void *)(intptr_t)b);
    for (int b = b0; b < b1; b++) pthread_join(th[b - b0], 0);
  }
  for (int b = 0; b < NB; b++) {
    int rho = blk_rho[b], sig = blk_sig[b];
    printf("BLOCK %d%d rank %d nrand %d hidden %d cols %d\n", rho, sig, RES[b].rank, NRAND, RES[b].nhidden, CJ[b]);
    int *cnt = calloc(T + 1, sizeof(int)); int maxdeg = -1;
    for (int i = 0; i < RES[b].rank; i++) { int c = RES[b].pivcol[i]; int deg = 0;
      for (int t = 0; t <= T; t++) if (joff[b][t] <= c && t >= rho + sig && ((t - rho - sig) & 1) == 0) deg = t;
      cnt[deg]++; if (deg > maxdeg) maxdeg = deg; }
    printf("PIVOTS %d%d", rho, sig); for (int t = 0; t <= T; t++) printf(" %d", cnt[t]); printf("\n");
    printf("NU %d%d %d\n", rho, sig, maxdeg);
    free(cnt);
  }
  return 0;
}
