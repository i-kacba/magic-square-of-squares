# Validate the normalisation and the exact local decomposition against PARI/GP 2.19.1 (ellheight).
#  (a) one-point: ellheight(E_n, P) vs 2*hhat(P), hhat(P) = h(X(P))/2 + xi(P) for a double P,
#      and vs the duplication limit h(X(2^k P))/(2*4^k) (independent of the xi formula);
#  (b) two-point: ellheight(E_n, A, B) vs sum_v A_v + (xi(A+B) - xi(A-B))/2.
# Usage: sage -python pari_check.py records.jsonl N
import sys, os, json, subprocess, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *
GP = os.environ.get('GP', 'gp')

def hX(X): return max(logabs(F(X.numerator)), logabs(F(X.denominator)))
def dup_limit(X, k=6):
    for _ in range(k): X = (X * X + 1) ** 2 / (4 * X * (X * X - 1))
    return hX(X) / (2 * 4 ** k)

def main():
    recs = [json.loads(l) for l in open(sys.argv[1])]
    N = int(sys.argv[2]); random.seed(1)
    sample = random.sample(recs, min(N, len(recs)))
    lines = []; mine = []
    for r in sample:
        cf = Config(r['m'], r['S'], r['D'])
        A = cf.P(r['i']) if r['kind'] in 'XP' else cf.Q(r['i'])
        B = cf.Q(r['j']) if r['kind'] in 'XQ' else cf.P(r['j'])
        n = cf.n
        ld = local_data(A, B, n)
        two = pairing_from_local(ld)
        hA = hX(A[0]) / 2 + xi(A[0])
        mine.append((two, 2 * hA, 2 * dup_limit(A[0]), r))
        xA, yA = n * A[0], n * n * A[1]; xB, yB = n * B[0], n * n * B[1]
        lines.append('[%d,%s,%s,%s,%s]' % (n, xA, yA, xB, yB))
    prog = 'default(realprecision,60);\nL=[%s];\nfor(k=1,#L,v=L[k];E=ellinit([-v[1]^2,0]);P=[v[2],v[3]];Q=[v[4],v[5]];' \
           'if(!ellisoncurve(E,P)||!ellisoncurve(E,Q),error("off curve"));' \
           'print(ellheight(E,P,Q)," ",ellheight(E,P)));\n' % ','.join(lines)
    res = subprocess.run([GP, '-q', '-s', '200M'], input=prog, capture_output=True, text=True, timeout=1200)
    out = [l.split() for l in res.stdout.strip().split('\n')]
    if len(out) != len(mine):
        print(res.stdout[-2000:], res.stderr[-2000:]); return
    worst2 = worst1 = worstd = 0
    for (two, h2, dl, r), (pq, pp) in zip(mine, out):
        pq, pp = float(pq), float(pp)
        worst2 = max(worst2, abs(pq - two)); worst1 = max(worst1, abs(pp - h2)); worstd = max(worstd, abs(pp - dl))
    print('pairs checked', len(mine))
    print('max |ellheight(E,A,B) - [sum_v A_v + (xi+ - xi-)/2]| =', '%.3e' % worst2)
    print('max |ellheight(E,A)   - 2*(h(X)/2 + xi)|            =', '%.3e' % worst1)
    print('max |ellheight(E,A)   - 2*dup-limit(k=6)|           =', '%.3e' % worstd)
    print('example: local %.12f  pari %s' % (mine[0][0], out[0][0][:20]))

main()
