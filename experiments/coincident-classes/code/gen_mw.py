# Held-out configurations: progressions of squares from doubles in E_n(Q) for congruent-number curves
# of rank >= 2 (generators from PARI ellrank), then cross configurations as in gen.py.
# A double T = 2R on y^2 = x^3 - n^2 x has x(T) = b^2 and x - n, x + n squares: roots (a,b,c)/q, step n.
# Usage: sage -python gen_mw.py out.txt CMAX n1 n2 ...
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *
from itertools import product
PMAX = int(os.environ.get("PMAX", "16"))
GP = os.environ.get('GP', 'gp')

def gens(n):
    prog = 'E=ellinit([-%d^2,0]);r=ellrank(E);G=ellsaturation(E,r[4],100);print(r[1]," ",r[2]);' \
           'for(k=1,#G,print(G[k][1]," ",G[k][2]))' % n
    out = subprocess.run([GP, '-q'], input=prog, capture_output=True, text=True, timeout=600).stdout.split('\n')
    lo, hi = map(int, out[0].split())
    pts = [tuple(F(t) for t in l.split()) for l in out[1:] if l.strip()]
    return lo, hi, pts

def addE(P, Q, n):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 == -y2: return None
        lam = (3 * x1 * x1 - n * n) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)

def mul(k, P, n):
    R = None; Q = P if k >= 0 else (P[0], -P[1]); k = abs(k)
    while k:
        if k & 1: R = addE(R, Q, n)
        Q = addE(Q, Q, n); k >>= 1
    return R

def qsqrt(q):
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    assert a * a == q.numerator and b * b == q.denominator
    return F(a, b)

def main():
    outp = sys.argv[1]; C = int(sys.argv[2]); ns = [int(t) for t in sys.argv[3:]]
    rows = []; seen = set()
    for n in ns:
        lo, hi, G = gens(n)
        print('n', n, 'rank bounds', lo, hi, 'gens', len(G), flush=True)
        progs = {}
        for cs in product(range(-C, C + 1), repeat=len(G)):
            if all(c == 0 for c in cs): continue
            R = None
            for c, g in zip(cs, G): R = addE(R, mul(c, g, n), n)
            if R is None: continue
            T = addE(R, R, n)
            if T is None: continue
            x = T[0]
            if x <= n: continue                    # need x - n > 0 for a positive progression
            a, b, c = qsqrt(x - n), qsqrt(x), qsqrt(x + n)
            q = 1
            for t in (a, b, c): q = q * t.denominator // gcd(q, t.denominator)
            roots = (int(a * q), int(b * q), int(c * q)); step = n * q * q
            g = gcd(gcd(roots[0], roots[1]), roots[2])
            roots = tuple(t // g for t in roots); step //= g * g
            progs[roots] = step
        plist = sorted(progs.items(), key=lambda t: t[0][1])[:PMAX]
        for (rR, dR), (rC, dC) in product(plist, plist):
            for i, j in product((-1, 0, 1), repeat=2):
                aa, bb = rR[j + 1], rC[i + 1]
                g = gcd(aa, bb); lam, mu = bb // g, aa // g
                D = lam * lam * dR; S = mu * mu * dC
                if S == D: continue
                m = (lam * aa) ** 2 - i * S - j * D
                if m == 0: continue
                f = gcd(gcd(abs(m), S), D); k2 = 1
                for p, e in factor(f).items(): k2 *= p ** (2 * (e // 2))
                m, S, D = m // k2, S // k2, D // k2
                if (m, S, D) in seen: continue
                seen.add((m, S, D)); rows.append((n, m, S, D, i, j))
    with open(outp, 'w') as fh:
        for r in rows: fh.write('%d %d %d %d %d %d\n' % r)
    print('configs', len(rows))

main()
