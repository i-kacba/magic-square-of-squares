"""Structure of boards with coordinates in F = Q(sqrt d) (Sage python).

For each canonical class from qzoo output: number of cells in the dominant F-class, whether the
centre is in it, the full opposite pairs, and for every two full pairs whether their Gaussian
phases w^2/m (in F(i)) differ by a root of unity (up to complex conjugation).
usage: sage -python qstruct.py d FILE...
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from qcanon import key
from fractions import Fraction as Fr
from collections import Counter
from sage.all import QQ, QuadraticField, NumberField, polygen

d = int(sys.argv[1])
F = QuadraticField(d, 'r'); r = F.gen()
x = polygen(QQ)
L = F.extension(x ** 2 + 1, 'ii') if not (F(-1)).is_square() else F
L = L.absolute_field('a') if L is not F else L
emb = F.embeddings(L)[0] if L is not F else (lambda u: u)
I = (L(-1)).sqrt()
roots = [u for u in L.roots_of_unity()]
res = Counter()
examples = {}
seen = set()
for fn in sys.argv[2:]:
    for line in open(fn):
        p = line.split()
        if len(p) < 8:
            continue
        m = (Fr(int(p[1])), Fr(int(p[2]))); S = (Fr(int(p[3])), Fr(int(p[4]))); D = (Fr(int(p[5])), Fr(int(p[6])))
        k = key(m, S, D, d)
        if k in seen:
            continue
        seen.add(k)
        s, t = k
        sF = QQ(s[0]) + QQ(s[1]) * r; tF = QQ(t[0]) + QQ(t[1]) * r
        cells = {(i, j): 1 + i * sF + j * tF for i in (-1, 0, 1) for j in (-1, 0, 1)}
        best = max(cells, key=lambda a: sum(1 for b in cells if (cells[b] / cells[a]).is_square()))
        ref = cells[best]
        sc = {a: cells[a] / ref for a in cells}
        nsq = sum(1 for a in sc if sc[a].is_square())
        centre = sc[(0, 0)].is_square()
        pairs = {'S': ((1, 0), (-1, 0)), 'D': ((0, 1), (0, -1)), 'S+D': ((1, 1), (-1, -1)), 'S-D': ((1, -1), (-1, 1))}
        full = [n for n, (a, b) in pairs.items() if sc[a].is_square() and sc[b].is_square()]
        rel = ()
        if centre:
            ph = []
            for n in full:
                a, b = pairs[n]
                zp = emb(sc[a].sqrt()); zm = emb(sc[b].sqrt())
                w = (zp + zm) / 2 + I * (zp - zm) / 2
                ph.append(w ** 2 / emb(sc[(0, 0)]))
            rel = tuple(any(ph[i_] / ph[j_] == u or ph[i_] * ph[j_] == u for u in roots)
                        for i_ in range(len(ph)) for j_ in range(i_ + 1, len(ph)))
        hour = ('S' in full and 'D' in full and ('S+D' in full or 'S-D' in full))
        sig = (nsq, centre, len(full), hour, rel)
        res[sig] += 1
        examples.setdefault(sig, (str(sF), str(tF)))
print(f"d={d}: field F(i) has {len(roots)} roots of unity; classes={len(seen)}")
for sig, n in sorted(res.items(), key=lambda kv: -kv[1]):
    print(f"  {n:4d}  nsq={sig[0]} centre_in_class={sig[1]} full_pairs={sig[2]} hourglass={sig[3]} phase_ratio_is_root_of_unity={sig[4]}  e.g. S/m={examples[sig][0]}, D/m={examples[sig][1]}")
