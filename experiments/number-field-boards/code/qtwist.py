"""Which D8 x sign symmetry (if any) maps a Q(sqrt d) board to its Galois conjugate (projectively)?
usage: python3 qtwist.py d FILE...   prints counts per symmetry type"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fractions import Fraction as Fr
from collections import Counter
from qcanon import key, div, conj, is_sq_F
d = int(sys.argv[1])
seen = {}
for fn in sys.argv[2:]:
    for line in open(fn):
        p = line.split()
        if len(p) < 8: continue
        m=(Fr(int(p[1])),Fr(int(p[2]))); S=(Fr(int(p[3])),Fr(int(p[4]))); D=(Fr(int(p[5])),Fr(int(p[6])))
        k = key(m, S, D, d)
        if k in seen: continue
        s = div(S, m, d); t = div(D, m, d)
        cs, ct = conj(s), conj(t)
        neg = lambda x: (-x[0], -x[1])
        typ = 'none'
        for name, (u, v) in {'identity (rational)': (s, t), 'central i,j->-i,-j': (neg(s), neg(t)),
                             'swap i<->j': (t, s), 'antiswap (i,j)->(-j,-i)': (neg(t), neg(s)),
                             'reflect i->-i': (neg(s), t), 'reflect j->-j': (s, neg(t)),
                             'rotate (i,j)->(-j,i)': (neg(t), s), 'rotate (i,j)->(j,-i)': (t, neg(s))}.items():
            if (cs, ct) == (u, v):
                typ = name; break
        seen[k] = typ
print(d, Counter(seen.values()))
