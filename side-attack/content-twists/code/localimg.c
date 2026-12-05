// Local images of the twist-class map on V.
//
//   ./localimg good P0 P1     for every prime 5 <= p < P1 (p >= P0): which of the 128 unit
//                              classes (mod the diagonal) are attained by smooth F_p-points
//                              of V (all 2^8 root signs).  Prints primes with missing
//                              classes and the missing list.
//   ./localimg padic p B K    p in {2,3}: integer triples (m,a,b) in [-B,B]^3, gcd 1, all nine
//                              values squares in Q_p; roots to precision p^K; all 256 sign
//                              patterns; prints the set of class vectors (mod diagonal) as
//                              hex integers, one per line, with a multiplicity.
//
// Class encoding: odd p: 2 bits (valuation parity, nonresidue bit); p=2: 3 bits (valuation
// parity, -1 bit, 5 bit).  A vector is 8 such fields; it is normalised by XOR with the field
// of line L0 (row i=0), so the L0 field is 0 and 7 fields remain.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static const int CI[9] = {-1,-1,-1,0,0,0,1,1,1};
static const int CJ[9] = {-1,0,1,-1,0,1,-1,0,1};
static int cellidx(int i, int j) { return (i + 1) * 3 + (j + 1); }
static int LN[8][3];
static void init_lines(void) {
  int k = 0;
  for (int i = -1; i <= 1; i++) { LN[k][0] = cellidx(i,-1); LN[k][1] = cellidx(i,0); LN[k][2] = cellidx(i,1); k++; }
  for (int j = -1; j <= 1; j++) { LN[k][0] = cellidx(-1,j); LN[k][1] = cellidx(0,j); LN[k][2] = cellidx(1,j); k++; }
  LN[6][0] = cellidx(-1,-1); LN[6][1] = cellidx(0,0); LN[6][2] = cellidx(1,1);
  LN[7][0] = cellidx(-1,1);  LN[7][1] = cellidx(0,0); LN[7][2] = cellidx(1,-1);
}
#define L0 1

/* ------------------------------------------------------------------ good primes */
static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static int is_prime(int n) { if (n < 2) return 0; for (int d = 2; (long)d * d <= n; d++) if (n % d == 0) return 0; return 1; }

static int gp, gnr; static int *gsqrt; static signed char *gleg;
static unsigned char gseen[128]; static int gnseen, gnodekeys; static long long gnsm, gnnode;
static void process_point(int m, int a, int b) {
  int p = gp; int val[9], ch = 0;
  for (int c = 0; c < 9; c++) {
    long v = ((long)m + (long)CI[c] * a + (long)CJ[c] * b) % p; if (v < 0) v += p;
    val[c] = (int)v;
    int l = gleg[val[c]];
    if (l == 0) continue;
    if (ch == 0) ch = l; else if (l != ch) return;
  }
  if (ch == 0) return;
  if (ch == -1) for (int c = 0; c < 9; c++) val[c] = (int)((long)val[c] * gnr % p);
  int r0[9];
  for (int c = 0; c < 9; c++) r0[c] = gsqrt[val[c]];
  for (int s = 0; s < 256; s++) {
    int r[9]; int k = 0;
    for (int c = 0; c < 9; c++) { if (c == 4) { r[c] = r0[c]; continue; } r[c] = ((s >> k) & 1) ? (p - r0[c]) % p : r0[c]; k++; }
    int bits[8], nodeL = -1, nn = 0;
    for (int L = 0; L < 8; L++) {
      long g = (2L * r[LN[L][1]] + r[LN[L][0]] + r[LN[L][2]]) % p;
      if (g == 0) g = ((2L * r[LN[L][1]] - r[LN[L][0]] - r[LN[L][2]]) % p + 2L * p) % p;
      if (g == 0) { nodeL = L; nn++; bits[L] = 0; continue; }
      bits[L] = (gleg[g] == -1);
    }
    if (nn > 1) continue;
    // at a node of line nodeL the fibre of X_u is rational iff the other coordinates match;
    // the nodeL coordinate is free
    for (int fb = 0; fb < (nn ? 2 : 1); fb++) {
      if (nn) bits[nodeL] = fb;
      int key = 0, k2 = 0;
      for (int L = 0; L < 8; L++) { if (L == L0) continue; key |= (bits[L] ^ bits[L0]) << k2; k2++; }
      if (!gseen[key]) { gseen[key] = 1; gnseen++; if (nn) gnodekeys++; }
      if (s == 0 && fb == 0) { if (nn) gnnode++; else gnsm++; }
    }
  }
}

static void good(int P0, int P1) {
  int maxp = P1 + 1;
  gsqrt = malloc(sizeof(int) * maxp);
  gleg = malloc(maxp);
  for (int p = (P0 < 5 ? 5 : P0); p < P1; p++) {
    if (!is_prime(p)) continue;
    gp = p;
    for (int x = 0; x < p; x++) { gleg[x] = -1; gsqrt[x] = -1; }
    gleg[0] = 0; gsqrt[0] = 0;
    for (int x = 1; x < p; x++) { int s = (int)((long)x * x % p); gleg[s] = 1; if (gsqrt[s] < 0) gsqrt[s] = x; }
    gnr = 2; while (gleg[gnr] != -1) gnr++;
    memset(gseen, 0, sizeof gseen); gnseen = gnodekeys = 0; gnsm = gnnode = 0;
    // the eight triple points (nodes of V lie over them)
    int tp[8][3] = {{1,1,0},{0,1,0},{p-1,1,0},{1,0,1},{0,0,1},{p-1,0,1},{0,1,p-1},{0,1,1}};
    for (int t = 0; t < 8; t++) process_point(tp[t][0], tp[t][1], tp[t][2]);
    int exhaustive = (p < 2500);
    long long iters = 0;
    if (exhaustive) {
      for (int a = 0; a < p && gnseen < 128; a++) for (int b = 0; b < p && gnseen < 128; b++) { process_point(1, a, b); iters++; }
      for (int b = 0; b < p && gnseen < 128; b++) { process_point(0, 1, b); iters++; }
      process_point(0, 0, 1);
    } else {
      for (long long it = 0; it < 60000000LL && gnseen < 128; it++) {
        process_point((int)(xr() % p), (int)(xr() % p), (int)(xr() % p)); iters++;
      }
    }
    if (gnseen < 128) {
      printf("INCOMPLETE p=%d mod8=%d %s seen=%d nodekeys=%d smoothP2=%lld nodeP2=%lld seenlist:", p, p % 8,
             exhaustive ? "exhaustive" : "SAMPLED", gnseen, gnodekeys, gnsm, gnnode);
      for (int k = 0; k < 128; k++) if (gseen[k]) printf(" %02x", k);
      printf("\n");
    } else if (p < 400 || p % 1000 < 12) {
      printf("full p=%d (after %lld P2 points)\n", p, iters);
    }
    fflush(stdout);
  }
}

/* ------------------------------------------------------------------ p-adic (p=2,3) */
static int P; static int K; static int ACC;   // work mod p^K, digits valid mod p^ACC
static u128 PK;
static u128 mulmod(u128 a, u128 b) { return (a * b) % PK; }   // PK < 2^63 keeps a*b < 2^126

static int vp(i128 x) { if (x == 0) return 999; int v = 0; if (x < 0) x = -x; while (x % P == 0) { x /= P; v++; } return v; }

// square root in Z_p of a unit u (u a square), result mod p^K
static int sqrt_unit(i128 u, u128 *res) {
  u128 U = (u128)(((u % (i128)PK) + (i128)PK) % (i128)PK);
  if (P == 2) {
    if ((U & 7) != 1) return 0;
    // Newton for inverse sqrt: y <- y*(3 - U y^2)/2, then x = U*y
    u128 y = 1;
    for (int it = 0; it < 8; it++) {
      u128 t = mulmod(U, mulmod(y, y));
      u128 three = 3 % PK;
      u128 d = (three + PK - t) % PK;           // 3 - U y^2, even
      y = mulmod(y, d) >> 1;                     // precision drops one bit per step; K chosen with slack
      y %= PK;
    }
    u128 x = mulmod(U, y);
    u128 AM = ((u128)1) << ACC;
    if (mulmod(x, x) % AM != U % AM) return -1;
    *res = x; return 1;
  } else { // P == 3
    int r = (int)(U % 3);
    if (r != 1) return 0;
    u128 x = 1;   // Newton x <- (x + U/x)/2 ; use x <- x - (x^2-U)/(2x) with inverse via pow
    for (int it = 0; it < 8; it++) {
      // inverse of 2x mod PK by extended Euclid on u128 not available simply; use Newton for inverse
      u128 t = (2 * x) % PK;
      u128 inv = 1; // inverse of t mod 3^K by Newton: inv <- inv*(2 - t*inv)
      // initial inverse mod 3
      inv = (t % 3 == 1) ? 1 : 2;
      for (int j = 0; j < 7; j++) { u128 e = mulmod(t, inv); inv = mulmod(inv, (2 + PK - e) % PK); }
      u128 f = (mulmod(x, x) + PK - U) % PK;
      x = (x + PK - mulmod(f, inv)) % PK;
    }
    if (mulmod(x, x) != U % PK) return -1;
    *res = x; return 1;
  }
}

static int field_of(i128 g, int *ok) {   // class bits of a nonzero p-adic integer known mod p^K
  *ok = 1;
  u128 G = (u128)(((g % (i128)PK) + (i128)PK) % (i128)PK);
  if (G == 0) { *ok = 0; return 0; }
  int v = 0; while (G % P == 0) { G /= P; v++; }
  if (v > ACC - 4) { *ok = 0; return 0; }
  if (P == 2) {
    int u = (int)(G & 7);
    int m1 = (u == 7 || u == 3), f5 = (u == 5 || u == 3);
    return (v & 1) | (m1 << 1) | (f5 << 2);
  } else {
    int u = (int)(G % 3);
    return (v & 1) | ((u == 2) << 1);
  }
}

#define HSIZE (1 << 24)
static uint64_t *hkey; static uint32_t *hcnt;
static void hadd(uint64_t k) {
  uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> 40;
  while (1) { h &= HSIZE - 1; if (hcnt[h] == 0) { hkey[h] = k; hcnt[h] = 1; return; } if (hkey[h] == k) { hcnt[h]++; return; } h++; }
}

static long long gcd3(long long a, long long b, long long c) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  if (c < 0) c = -c;
  while (b) { long long t = a % b; a = b; b = t; }
  while (c) { long long t = a % c; a = c; c = t; }
  return a;
}

static void padic(int p, int B, int k) {
  P = p; K = k; PK = 1; for (int i = 0; i < K; i++) PK *= p;
  ACC = (p == 2) ? K - 12 : K - 2;
  hkey = calloc(HSIZE, 8); hcnt = calloc(HSIZE, 4);
  int fw = (p == 2) ? 3 : 2;
  long long npts = 0;
  for (int m = -B; m <= B; m++) for (int a = -B; a <= B; a++) for (int b = -B; b <= B; b++) {
    if (gcd3(m, a, b) != 1) continue;
    i128 val[9]; int ok = 1;
    for (int c = 0; c < 9; c++) val[c] = (i128)m + (i128)CI[c] * a + (i128)CJ[c] * b;
    // all squares in Q_p (zero allowed)
    u128 root[9];
    for (int c = 0; c < 9 && ok; c++) {
      if (val[c] == 0) { root[c] = 0; continue; }
      int v = vp(val[c]); if (v & 1) { ok = 0; break; }
      i128 u = val[c]; for (int t = 0; t < v; t++) u /= p;
      u128 s; int r = sqrt_unit(u, &s);
      if (r != 1) { ok = 0; break; }
      u128 pw = 1; for (int t = 0; t < v / 2; t++) pw *= p;
      root[c] = mulmod(s, pw);
    }
    if (!ok) continue;
    npts++;
    for (int s = 0; s < 256; s++) {
      i128 r[9]; int kk = 0;
      for (int c = 0; c < 9; c++) {
        if (c == 4) { r[c] = (i128)root[c]; continue; }
        r[c] = ((s >> kk) & 1) ? -(i128)root[c] : (i128)root[c]; kk++;
      }
      int fields[8]; int good = 1;
      for (int L = 0; L < 8 && good; L++) {
        i128 g = 2 * r[LN[L][1]] + r[LN[L][0]] + r[LN[L][2]];
        int okf; int f = field_of(g, &okf);
        if (!okf) { g = 2 * r[LN[L][1]] - r[LN[L][0]] - r[LN[L][2]]; f = field_of(g, &okf); }
        if (!okf) { good = 0; break; }
        fields[L] = f;
      }
      if (!good) continue;
      uint64_t key = 0; int sh = 0;
      for (int L = 0; L < 8; L++) { if (L == L0) continue; key |= (uint64_t)(fields[L] ^ fields[L0]) << sh; sh += fw; }
      hadd(key);
    }
  }
  fprintf(stderr, "p=%d B=%d K=%d local points=%lld\n", p, B, K, npts);
  for (long h = 0; h < HSIZE; h++) if (hcnt[h]) printf("%llx %u\n", (unsigned long long)hkey[h], hcnt[h]);
}

int main(int argc, char **argv) {
  init_lines();
  if (argc >= 4 && !strcmp(argv[1], "good")) good(atoi(argv[2]), atoi(argv[3]));
  else if (argc >= 5 && !strcmp(argv[1], "padic")) padic(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
  else { fprintf(stderr, "usage\n"); return 1; }
  return 0;
}
