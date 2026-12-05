/* jetsq.c -- multi-point jet profile on the normal model of X (or a cover given by SMASK).
 * Points q_k over the trivial point of P^2, each given by root signs eta (9) and sheet signs s (8):
 * near q: z_c = eta_c sqrt(1 + i u + j v); g_L = 2w+x+y, h_L = 2w-x-y, b_L = x-y;
 *   if g_L(q) != 0: u_L = s_L sqrt(g_L), v_L = b_L/u_L ; else v_L = s_L sqrt(h_L), u_L = b_L/v_L.
 * V_D sampled by products of D random linear forms in the coordinates (same forms at every point).
 * Columns: for each degree t, for each point, the values F_t(lam_r, 1), r = 0..t (no symmetry split).
 * Pivot degree of a row = min over points of the order (vanishing to order >= t at ALL points).
 * Test columns: restriction to the 8 degenerate directions at every point (base-locus test).
 * Needs P = 1 mod 8; sqrt(2), sqrt(-1) mod P passed in.
 * usage: jetsq SMASK D T NRAND NPOOL P SQRT2 SQRTM1 SEED TT NTH POINTSFILE
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef uint64_t u64; typedef uint32_t u32;
static u64 P, SQ2, SQM1; static double PD, PINV;
static u64 mulm(u64 a, u64 b) { return (a * b) % P; }
static u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static u64 invm(u64 a) { return powm(a, P - 2); }
static u64 rs;
static u64 rnd(void) { u64 z = (rs += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
static void smul(const u32 *a, const u32 *b, u32 *c, int n) { for (int t = 0; t < n; t++) { u64 s = 0; for (int k = 0; k <= t; k++) s += (u64)a[k] * b[t - k]; c[t] = (u32)(s % P); } }
static void ssqrt1(const u32 *f, u32 *s, int n) { u64 inv2 = invm(2); s[0] = 1; for (int m = 1; m < n; m++) { u64 acc = 0; for (int k = 1; k < m; k++) acc += (u64)s[k] * s[m - k]; acc %= P; s[m] = (u32)mulm((f[m] + P - acc) % P, inv2); } }
static void sdiv(const u32 *b, const u32 *u, u32 *q, int n) { u64 iu = invm(u[0]); for (int m = 0; m < n; m++) { u64 acc = 0; for (int k = 1; k <= m; k++) acc += (u64)u[k] * q[m - k]; acc %= P; q[m] = (u32)mulm((b[m] + P - acc) % P, iu); } }
static int MID[8], EX[8], EY[8];
static int ridx(int i, int j) { return (i + 1) * 3 + (j + 1); }
static void setup_lines(void) {
  for (int j = -1; j <= 1; j++) { int L = j + 1; MID[L] = ridx(0, j); EX[L] = ridx(-1, j); EY[L] = ridx(1, j); }
  for (int i = -1; i <= 1; i++) { int L = 4 + i; MID[L] = ridx(i, 0); EX[L] = ridx(i, -1); EY[L] = ridx(i, 1); }
  MID[6] = ridx(0, 0); EX[6] = ridx(-1, -1); EY[6] = ridx(1, 1); MID[7] = ridx(0, 0); EX[7] = ridx(-1, 1); EY[7] = ridx(1, -1);
}
static int SMASK, NC, NPT;
static int ETA[8][9], SG[8][8];
static u64 sqrtc(long c) { /* c in {4,2,-2,-4} */
  if (c == 4) return 2; if (c == -4) return mulm(2, SQM1); if (c == 2) return SQ2; if (c == -2) return mulm(SQ2, SQM1);
  fprintf(stderr, "bad const %ld\n", c); exit(1);
}
static u64 modc(long c) { return (u64)((c % (long)P + (long)P) % (long)P); }
static void coords_line(int k, u64 lam, u64 mu, int n, u32 *out) {
  u32 *root = calloc((size_t)9 * n, 4), *f = calloc(n, 4), *tmp = calloc(n, 4), *g = calloc(n, 4), *h = calloc(n, 4), *b = calloc(n, 4);
  for (int i = -1; i <= 1; i++) for (int j = -1; j <= 1; j++) {
    memset(f, 0, 4 * (size_t)n); f[0] = 1; if (n > 1) f[1] = (u32)((modc(i) * lam + modc(j) * mu) % P);
    ssqrt1(f, tmp, n); int c = ridx(i, j); u64 sg = ETA[k][c] > 0 ? 1 : P - 1;
    for (int t = 0; t < n; t++) root[(size_t)c * n + t] = (u32)mulm(tmp[t], sg);
  }
  int c = 0;
  for (int q = 0; q < 9; q++) memcpy(out + (size_t)(c++) * n, root + (size_t)q * n, 4 * (size_t)n);
  u32 *uu = calloc((size_t)8 * n, 4), *vv = calloc((size_t)8 * n, 4);
  for (int L = 0; L < 8; L++) if (SMASK >> L & 1) {
    u32 *w = root + (size_t)MID[L] * n, *x = root + (size_t)EX[L] * n, *y = root + (size_t)EY[L] * n;
    for (int t = 0; t < n; t++) { g[t] = (u32)((2 * (u64)w[t] + x[t] + y[t]) % P); h[t] = (u32)((2 * (u64)w[t] + 2 * (u64)P - x[t] - y[t]) % P); b[t] = (u32)(((u64)x[t] + P - y[t]) % P); }
    long g0 = 2 * ETA[k][MID[L]] + ETA[k][EX[L]] + ETA[k][EY[L]], h0 = 2 * ETA[k][MID[L]] - ETA[k][EX[L]] - ETA[k][EY[L]];
    u64 s = SG[k][L] > 0 ? 1 : P - 1;
    u32 *U = uu + (size_t)L * n, *Vv = vv + (size_t)L * n;
    if (g0 != 0) {
      u64 ig = invm(modc(g0)); for (int t = 0; t < n; t++) f[t] = (u32)mulm(g[t], ig);
      ssqrt1(f, tmp, n); u64 cst = mulm(sqrtc(g0), s); for (int t = 0; t < n; t++) U[t] = (u32)mulm(tmp[t], cst);
      sdiv(b, U, Vv, n);
    } else {
      u64 ih = invm(modc(h0)); for (int t = 0; t < n; t++) f[t] = (u32)mulm(h[t], ih);
      ssqrt1(f, tmp, n); u64 cst = mulm(sqrtc(h0), s); for (int t = 0; t < n; t++) Vv[t] = (u32)mulm(tmp[t], cst);
      sdiv(b, Vv, U, n);
    }
  }
  for (int L = 0; L < 8; L++) for (int M = L + 1; M < 8; M++) if ((SMASK >> L & 1) && (SMASK >> M & 1)) {
    smul(uu + (size_t)L * n, uu + (size_t)M * n, out + (size_t)(c++) * n, n);
    smul(uu + (size_t)L * n, vv + (size_t)M * n, out + (size_t)(c++) * n, n);
    smul(vv + (size_t)L * n, uu + (size_t)M * n, out + (size_t)(c++) * n, n);
    smul(vv + (size_t)L * n, vv + (size_t)M * n, out + (size_t)(c++) * n, n);
  }
  if (c != NC) { fprintf(stderr, "NC mismatch\n"); exit(1); }
  free(root); free(f); free(tmp); free(g); free(h); free(b); free(uu); free(vv);
}
static int D, T, NRAND, NPOOL, TT, NTH, NL, NLINES;
static u64 lam[4096], line_la[8192], line_mu[8192];
static int line_len[8192]; static size_t *pool_off; static u32 *pool; static u32 *R; static int *eidx;
static const int tdir[8][2] = {{0, 1}, {1, 0}, {1, 1}, {1, -1}, {2, 1}, {2, -1}, {1, 2}, {1, -2}};
static int *joff; static int CJ, CT, NCOL; static u32 *Mat;
/* pool index: line li, point k */
static size_t poff(int li, int k) { return pool_off[li] + (size_t)k * NPOOL * line_len[li]; }
static int next_job; static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static void *pool_worker(void *arg) {
  (void)arg;
  for (;;) {
    pthread_mutex_lock(&mtx); int job = next_job++; pthread_mutex_unlock(&mtx);
    if (job >= NLINES * NPT) break;
    int li = job / NPT, k = job % NPT, n = line_len[li];
    u32 *co = malloc((size_t)NC * n * 4); coords_line(k, line_la[li], line_mu[li], n, co);
    u32 *pl = pool + poff(li, k);
    for (int q = 0; q < NPOOL; q++) for (int t = 0; t < n; t++) { u64 s = 0; for (int i = 0; i < NC; i++) s += (u64)R[(size_t)q * NC + i] * co[(size_t)i * n + t]; pl[(size_t)q * n + t] = (u32)(s % P); }
    free(co);
  }
  return NULL;
}
static void elem(int kk, int li, int k, u32 *out, u32 *tmp) {
  int n = line_len[li]; u32 *pl = pool + poff(li, k);
  memcpy(out, pl + (size_t)eidx[(size_t)kk * D] * n, 4 * (size_t)n);
  for (int d = 1; d < D; d++) { smul(out, pl + (size_t)eidx[(size_t)kk * D + d] * n, tmp, n); memcpy(out, tmp, 4 * (size_t)n); }
}
typedef struct { int lo, hi; } rng_t;
static void *gen_worker(void *arg) {
  rng_t *rg = arg; int nmax = (T > TT ? T : TT) + 1; u32 *e = malloc(4 * (size_t)nmax), *tmp = malloc(4 * (size_t)nmax);
  for (int kk = rg->lo; kk < rg->hi; kk++) {
    u32 *row = Mat + (size_t)kk * NCOL;
    for (int k = 0; k < NPT; k++) for (int r = 0; r < NL; r++) {
      elem(kk, r, k, e, tmp);
      for (int t = r; t <= T; t++) row[joff[t] + k * (t + 1) + r] = e[t];
    }
    for (int k = 0; k < NPT; k++) for (int d = 0; d < 8; d++) {
      elem(kk, NL + d, k, e, tmp);
      memcpy(row + CJ + (size_t)(k * 8 + d) * (TT + 1), e, 4 * (size_t)(TT + 1));
    }
  }
  free(e); free(tmp); return NULL;
}
static inline double redd(double a) { double q = floor(a * PINV); double r = a - q * PD; if (r < 0) r += PD; if (r >= PD) r -= PD; return r; }
int main(int argc, char **argv) {
  if (argc < 13) { fprintf(stderr, "usage\n"); return 1; }
  SMASK = atoi(argv[1]); D = atoi(argv[2]); T = atoi(argv[3]); NRAND = atoi(argv[4]); NPOOL = atoi(argv[5]);
  P = strtoull(argv[6], 0, 10); SQ2 = strtoull(argv[7], 0, 10); SQM1 = strtoull(argv[8], 0, 10); rs = strtoull(argv[9], 0, 10);
  TT = atoi(argv[10]); NTH = atoi(argv[11]); PD = (double)P; PINV = 1.0 / PD;
  if (mulm(SQ2, SQ2) != 2 || mulm(SQM1, SQM1) != P - 1) { fprintf(stderr, "bad sqrt\n"); return 1; }
  FILE *fp = fopen(argv[12], "r"); NPT = 0;
  while (NPT < 8) { int ok = 1; for (int c = 0; c < 9; c++) if (fscanf(fp, "%d", &ETA[NPT][c]) != 1) ok = 0; if (!ok) break;
    for (int L = 0; L < 8; L++) if (fscanf(fp, "%d", &SG[NPT][L]) != 1) ok = 0; if (!ok) break; NPT++; }
  fclose(fp);
  setup_lines(); int ns = __builtin_popcount(SMASK); NC = 9 + 4 * ns * (ns - 1) / 2;
  if (D == 1) NPOOL = NRAND;
  NL = T + 1; NLINES = NL + 8;
  for (int r = 0; r < NL; r++) { for (;;) { u64 x = rnd() % P; if (!x) continue; int ok = 1; for (int s2 = 0; s2 < r; s2++) if (lam[s2] == x) ok = 0; if (ok) { lam[r] = x; break; } } line_la[r] = lam[r]; line_mu[r] = 1; line_len[r] = T + 1; }
  for (int d = 0; d < 8; d++) { line_la[NL + d] = modc(tdir[d][0]); line_mu[NL + d] = modc(tdir[d][1]); line_len[NL + d] = TT + 1; }
  pool_off = malloc(sizeof(size_t) * NLINES); size_t off = 0;
  for (int li = 0; li < NLINES; li++) { pool_off[li] = off; off += (size_t)NPT * NPOOL * line_len[li]; }
  pool = malloc(off * 4); R = malloc((size_t)NPOOL * NC * 4);
  for (size_t i = 0; i < (size_t)NPOOL * NC; i++) R[i] = (u32)(rnd() % P);
  eidx = malloc(sizeof(int) * (size_t)NRAND * D);
  for (int kk = 0; kk < NRAND; kk++) for (int d = 0; d < D; d++) eidx[(size_t)kk * D + d] = (D == 1) ? kk : (int)(rnd() % NPOOL);
  joff = malloc(sizeof(int) * (T + 2)); CJ = 0; for (int t = 0; t <= T; t++) { joff[t] = CJ; CJ += NPT * (t + 1); }
  CT = NPT * 8 * (TT + 1); NCOL = CJ + CT;
  Mat = calloc((size_t)NRAND * NCOL, 4); if (!Mat) { fprintf(stderr, "oom\n"); return 1; }
  fprintf(stderr, "S=%d NC=%d D=%d T=%d NRAND=%d NPT=%d cols=%d matrixMB=%zu poolMB=%zu\n", SMASK, NC, D, T, NRAND, NPT, NCOL, ((size_t)NRAND * NCOL * 4) >> 20, (off * 4) >> 20);
  pthread_t th[64]; next_job = 0;
  for (int i = 0; i < NTH; i++) pthread_create(&th[i], 0, pool_worker, 0);
  for (int i = 0; i < NTH; i++) pthread_join(th[i], 0);
  rng_t rg[64];
  for (int i = 0; i < NTH; i++) { rg[i].lo = (int)((long)NRAND * i / NTH); rg[i].hi = (int)((long)NRAND * (i + 1) / NTH); pthread_create(&th[i], 0, gen_worker, &rg[i]); }
  for (int i = 0; i < NTH; i++) pthread_join(th[i], 0);
  free(pool);
  /* elimination */
  u32 **row = malloc(sizeof(u32 *) * NRAND); for (int i = 0; i < NRAND; i++) row[i] = Mat + (size_t)i * NCOL;
  int *pivdeg = malloc(sizeof(int) * NRAND); int rank = 0; int deg = 0;
  for (int cidx = 0; cidx < CJ && rank < NRAND; cidx++) {
    while (deg < T && joff[deg + 1] <= cidx) deg++;
    int piv = -1; for (int i = rank; i < NRAND; i++) if (row[i][cidx]) { piv = i; break; }
    if (piv < 0) continue;
    u32 *tp = row[piv]; row[piv] = row[rank]; row[rank] = tp;
    u32 *pr = row[rank]; u64 iv = invm(pr[cidx]);
    for (int j = cidx; j < NCOL; j++) pr[j] = (u32)mulm(pr[j], iv);
    for (int i = rank + 1; i < NRAND; i++) { u32 *ri = row[i]; u32 fct = ri[cidx]; if (!fct) continue; double fd = (double)(P - fct);
      for (int j = cidx; j < NCOL; j++) ri[j] = (u32)redd((double)ri[j] + fd * (double)pr[j]); }
    pivdeg[rank++] = deg;
  }
  int hidden = 0; for (int i = rank; i < NRAND; i++) { for (int j = CJ; j < NCOL; j++) if (row[i][j]) { hidden++; break; } }
  int *cnt = calloc(T + 1, sizeof(int)); int nu = -1; for (int i = 0; i < rank; i++) { cnt[pivdeg[i]]++; if (pivdeg[i] > nu) nu = pivdeg[i]; }
  printf("RANK %d NRAND %d HIDDEN %d NU %d\nPIVOTS", rank, NRAND, hidden, nu); for (int t = 0; t <= T; t++) printf(" %d", cnt[t]); printf("\n");
  FILE *fo = fopen("rows.txt", "w");
  for (int i = 0; i < rank; i++) { fprintf(fo, "%d", pivdeg[i]);
    for (int k = 0; k < NPT; k++) for (int d = 0; d < 8; d++) { int ord = -1; u32 *tp = row[i] + CJ + (size_t)(k * 8 + d) * (TT + 1); for (int t = 0; t <= TT; t++) if (tp[t]) { ord = t; break; } fprintf(fo, " %d", ord); }
    fprintf(fo, "\n"); }
  fclose(fo);
  return 0;
}
