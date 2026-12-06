# PARI cross-check of 2<A,B> = (1/4) log(N+/N-) + A_inf + (xi+ - xi-)/2 on held-out (large) configurations.
# Usage: python3 pari_check_mw.py configs.txt N
import sys, os, random, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import gcd, isqrt, log
from core import add, neg, logabs, xi
GP = os.environ.get('GP', 'gp')
def issq(n): return n >= 0 and isqrt(n) ** 2 == n
lines = open(sys.argv[1]).read().split('\n'); random.seed(7); random.shuffle(lines)
mine = []; gpl = []
for line in lines:
    if len(mine) >= int(sys.argv[2]): break
    t = line.split()
    if not t: continue
    n, m, S, D, i, j = map(int, t[:6])
    d, s = isqrt(D // n), isqrt(S // n)
    cell = lambda a, b: m + a * S + b * D
    if not all(issq(cell(i, b)) for b in (-1, 0, 1)) or not all(issq(cell(a, j)) for a in (-1, 0, 1)): continue
    yP = isqrt(cell(i, -1)) * isqrt(cell(i, 0)) * isqrt(cell(i, 1)); yQ = isqrt(cell(-1, j)) * isqrt(cell(0, j)) * isqrt(cell(1, j))
    A = (F(m + i * S, D), F(yP, n * n * d ** 3)); B = (F(m + j * D, S), F(yQ, n * n * s ** 3))
    if A[0] == B[0]: continue
    Xp = add(A, B, n)[0]; Xm = add(A, neg(B), n)[0]
    two = 0.25 * (logabs(F(Xp.denominator)) - logabs(F(Xm.denominator))) \
        + 0.25 * (max(0.0, logabs(Xp)) - max(0.0, logabs(Xm))) + (xi(Xp) - xi(Xm)) / 2
    mine.append((two, len(str(m))))
    gpl.append('[%d,%s,%s,%s,%s]' % (n, n * A[0], n * n * A[1], n * B[0], n * n * B[1]))
prog = 'default(realprecision,80);L=[%s];for(k=1,#L,v=L[k];E=ellinit([-v[1]^2,0]);print(ellheight(E,[v[2],v[3]],[v[4],v[5]])))' % ','.join(gpl)
out = subprocess.run([GP, '-q', '-s', '400M'], input=prog, capture_output=True, text=True, timeout=1500).stdout.split()
worst = max(abs(float(o) - t[0]) for o, t in zip(out, mine))
print('held-out pairs', len(mine), 'max digits of m', max(t[1] for t in mine), 'max |PARI - local| = %.2e' % worst)
