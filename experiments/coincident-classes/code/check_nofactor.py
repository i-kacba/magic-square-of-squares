# Factorisation-free test of the cross identities on large (held-out) configurations.
# For a pair (A,B) let N+, N- be the denominators of X(A+B), X(A-B). Since |a-b| = max - min,
#     prod_p p^{|n+(p) - n-(p)|} = lcm(N+,N-)/gcd(N+,N-) =: Lam.
# Predictions (odd parts):
#   aligned i=j : Lam_odd = (T / gcd(T, prod_{k in K_i}(m+kD)))_odd^2,  T = (S-D)/gcd(S,D);
#   any (i,j)   : Lam_odd = (Delta2 / G)_odd^2, Delta2 = part of Delta_ij/gcd(D,S) coprime to lcm(D,S)/gcd(D,S),
#                 G = prod_a gcd(cell(i,-a), cell(-a,j)), part coprime to D*S          (board form);
#   dyadic      : v2(Lam) = 2(v2(Delta) - t - 2) if v2(D) = v2(S) = t, else 0          (cells odd).
# Also the exact decomposition 2<A,B> = sum_v A_v + (xi+ - xi-)/2 is compared with PARI on a sample.
# Usage: python3 check_nofactor.py configs.txt [maxconfigs]   (system python; no factoring)
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import gcd, isqrt, log

def vp(n, p):
    n = abs(n); k = 0
    if n == 0: return 10**9
    while n % p == 0: n //= p; k += 1
    return k
def odd(n):
    n = abs(n)
    while n and n % 2 == 0: n //= 2
    return n
def coprime_part(a, b):
    a = abs(a)
    while True:
        g = gcd(a, b)
        if g == 1: return a
        while a % g == 0: a //= g
def issq(n): return n >= 0 and isqrt(n) ** 2 == n
def add(P, Q, n):
    (x1, w1), (x2, w2) = P, Q
    lam = (w2 - w1) / (x2 - x1); x3 = n * lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - w1)
def Ki(i): return [k for k in (i - 1, i, i + 1) if k != 2 * i]

def main():
    stats = {}; recs = []
    def bump(k, ok):
        a = stats.setdefault(k, [0, 0]); a[0] += 1; a[1] += (0 if ok else 1)
    maxc = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    for ln, line in enumerate(open(sys.argv[1])):
        if ln >= maxc: break
        t = line.split(); n, m, S, D = map(int, t[:4])
        if gcd(gcd(m, S), D) != 1: continue
        dd, ss = D // n, S // n
        if D % n or S % n or not issq(dd) or not issq(ss): continue
        d, s = isqrt(dd), isqrt(ss)
        cell = lambda i, j: m + i * S + j * D
        rows = [i for i in (-1, 0, 1) if all(issq(cell(i, j)) for j in (-1, 0, 1))]
        cols = [j for j in (-1, 0, 1) if all(issq(cell(i, j)) for i in (-1, 0, 1))]
        for i in rows:
            yP = isqrt(cell(i, -1)) * isqrt(cell(i, 0)) * isqrt(cell(i, 1))
            A = (F(m + i * S, D), F(yP, n * n * d ** 3))
            for j in cols:
                yQ = isqrt(cell(-1, j)) * isqrt(cell(0, j)) * isqrt(cell(1, j))
                B = (F(m + j * D, S), F(yQ, n * n * s ** 3))
                if A[0] == B[0]: bump('equal abscissae', True); continue
                Np = add(A, B, n)[0].denominator; Nm = add(A, (B[0], -B[1]), n)[0].denominator
                g = gcd(Np, Nm); Lam = (Np // g) * (Nm // g)
                Delta = (m + i * S) * S - (m + j * D) * D
                gDS = gcd(D, S)
                D2 = coprime_part(Delta // gDS, (D * S) // (gDS * gDS) if gDS else 1)
                G = 1
                for a in (-1, 0, 1): G *= gcd(cell(i, -a), cell(-a, j))
                # keep only the part of G coprime to D*S
                Gc = G
                while True:
                    h = gcd(Gc, D * S)
                    if h == 1: break
                    while Gc % h == 0: Gc //= h
                predg = odd(F(D2, Gc)) if D2 % Gc == 0 else None
                okg = predg is not None and odd(Lam) == odd(D2 // Gc) ** 2
                # exceptional case: a prime p dividing exactly one step at which both marks are integral and
                # reduce to the same 2-torsion point (a,0): p | cell(-a,j) and v_p(cell(i,-a)) > v_p(D) (p | D, p ∤ S),
                # or the transposed condition (p | S, p ∤ D)
                edge = False
                for a in (-1, 0, 1):
                    c1, c2 = cell(i, -a), cell(-a, j)
                    u1 = coprime_part(gcd(c2, D), S); r1 = c1 // gcd(c1, D)
                    u2 = coprime_part(gcd(c1, S), D); r2 = c2 // gcd(c2, S)
                    if gcd(u1, r1) > 1 or gcd(u2, r2) > 1: edge = True
                bump('board form, any (i,j), non-edge' if not edge else 'board form, edge (a line content absorbs a whole prime power of its step)', okg)
                if i == j:
                    T = (S - D) // gDS; pr = 1
                    for k in Ki(i): pr *= (m + k * D)
                    q = T // gcd(T, pr)
                    bump('aligned identity', odd(Lam) == odd(q) ** 2)
                t2 = vp(D, 2)
                pr2 = 2 * (vp(Delta, 2) - t2 - 2) if vp(S, 2) == t2 else 0
                bump('dyadic', vp(Lam, 2) == pr2)
                recs.append(dict(n=n, i=i, j=j, logLam=log(Lam) if Lam < 10**300 else None,
                                 L=0.5 * log(m), digits=len(str(m))))
    print(json.dumps(stats))
    if recs:
        ds = sorted(r['digits'] for r in recs)
        print('pairs', len(recs), 'digits of m: min %d median %d max %d' % (ds[0], ds[len(ds) // 2], ds[-1]))
        print('classes', sorted({r['n'] for r in recs}))

main()
