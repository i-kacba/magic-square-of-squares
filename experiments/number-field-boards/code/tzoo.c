/* tzoo.c -- Galois-twisted boards over F = Q(sqrt d), d > 0 squarefree:
 * (m, S, D) = (m, s sqrt d, t sqrt d) with integers m, s, t, so the cells are m + (i s + j t) sqrt d.
 * The eight outer cells are squares in F iff each offset u in {s, t, s+t, |s-t|} is u = 2pq with
 * p^2 + d q^2 = m, p + q sqrt d in O_F (p, q in Z, or in Z/2 with p = q mod 1 when d = 1 mod 4).
 * The centre m is a square in F iff m in Q^2 or d Q^2 (then all nine cells are F-squares).
 * Exhaustive for m <= M (m is the rational centre; every cell has norm m^2 - d u^2 > 0? no: any sign).
 * For d = 1 this is the rational problem with eight square outer cells (centre arbitrary).
 * usage: tzoo d M [W]   output: d m s t centre_is_F_square
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static ll isq(ll n) { if (n < 0) return -1; ll r = (ll)sqrtl((long double)n); while (r*r > n) r--; while ((r+1)*(r+1) <= n) r++; return r; }
static int issq(ll n) { if (n < 0) return 0; ll r = isq(n); return r*r == n; }
static int cmpll(const void *a, const void *b) { ll x = *(const ll*)a, y = *(const ll*)b; return x < y ? -1 : x > y; }

int main(int argc, char **argv) {
    ll d = atoll(argv[1]); ll M = atoll(argv[2]); ll W = argc > 3 ? atoll(argv[3]) : 2000000;
    int half = (d % 4 == 1); /* work with 4m = P^2 + d Q^2, offsets 2u = P*Q (doubled) when d = 1 mod 4 */
    ll scale = half ? 4 : 1;
    /* bucket: for m in window, list of doubled offsets 2u (or u) */
    ll *cnt = malloc(sizeof(ll) * (W + 1));
    ll *start = malloc(sizeof(ll) * (W + 2));
    ll cap = 0; ll *buf = NULL;
    ll found = 0;
    for (ll A = 1; A <= M; A += W) {
        ll Bm = A + W - 1; if (Bm > M) Bm = M; ll n = Bm - A + 1;
        memset(cnt, 0, sizeof(ll) * (n + 1));
        /* pass 1: count; pass 2: fill */
        for (int pass = 0; pass < 2; pass++) {
            if (pass == 1) { start[0] = 0; for (ll k = 0; k < n; k++) start[k+1] = start[k] + cnt[k];
                if (start[n] > cap) { cap = start[n] * 2 + 16; buf = realloc(buf, sizeof(ll) * cap); }
                memset(cnt, 0, sizeof(ll) * (n + 1)); }
            ll lo = A * scale, hi = Bm * scale; /* N = P^2 + d Q^2 in [lo, hi] */
            for (ll Q = 1; d * Q * Q <= hi; Q++) {
                ll rest_lo = lo - d*Q*Q, rest_hi = hi - d*Q*Q;
                ll P0 = rest_lo <= 1 ? 1 : isq(rest_lo - 1) + 1; ll P1 = isq(rest_hi);
                for (ll P = P0; P <= P1; P++) {
                    if (half && ((P ^ Q) & 1)) continue;
                    ll N = P*P + d*Q*Q; if (half && (N & 3)) continue;
                    ll m = N / scale; ll k = m - A;
                    ll off = P * Q; /* = 2u when half, = u/2 otherwise; consistent within one d */
                    if (pass == 0) cnt[k]++; else buf[start[k] + cnt[k]++] = off;
                }
            }
        }
        for (ll k = 0; k < n; k++) {
            ll c = start[k+1] - start[k]; if (c < 4) continue;
            ll *L = buf + start[k]; qsort(L, c, sizeof(ll), cmpll);
            ll m = A + k;
            /* need s < t (distinct offsets, t != 2s) with s+t and t-s in L */
            for (ll a = 0; a < c; a++) for (ll b = a+1; b < c; b++) {
                ll s = L[a], t = L[b]; if (s == t || t == 2*s) continue;
                ll want1 = s + t, want2 = t - s;
                if (!bsearch(&want1, L, c, sizeof(ll), cmpll) || !bsearch(&want2, L, c, sizeof(ll), cmpll)) continue;
                if (want2 == s) continue; /* t = 2s already excluded */
                int csq = issq(m) || (m % d == 0 && issq(m / d));
                /* offsets in units: u = 2*off (non-half) or u = off/2 (half): print u doubled to stay integral */
                ll S2 = half ? s : 4*s, T2 = half ? t : 4*t; /* = 2u */
                printf("%lld %lld %lld %lld %d\n", d, m, S2, T2, csq);
                found++;
            }
        }
    }
    fprintf(stderr, "d=%lld M=%lld found %lld\n", d, M, found);
    return 0;
}
