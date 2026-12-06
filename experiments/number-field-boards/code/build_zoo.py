"""Merge kernel outputs into the canonical rational-entry zoo with source tags.

usage: python3 build_zoo.py OUT.tsv NTRI NLINE file:tag ...
Each input is zoo.c output (tri/line lines) or a 'm S D ...' list (catalogue).
OUT columns: m S D nclasses maxabs exhaustive sources
  exhaustive = 'full' if max|entry| <= NLINE (every board with <= 4 classes found),
               'noncollinear' if max|entry| <= NTRI (complete except boards whose 3-cell classes are all collinear),
               'no' otherwise.
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from canon import canon, cells

out, ntri, nline = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
zoo = {}
for spec in sys.argv[4:]:
    fn, tag = spec.rsplit(':', 1)
    for line in open(fn):
        p = line.split()
        if not p:
            continue
        try:
            if p[0] in ('tri', 'line', 'brute'):
                m, S, D = map(int, p[1:4])
            else:
                m, S, D = map(int, p[0:3])
        except ValueError:
            continue
        c = canon(m, S, D)
        zoo.setdefault(c, set()).add(tag)
with open(out, 'w') as f:
    for c in sorted(zoo, key=lambda c: (max(abs(x) for x in cells(*c)), c)):
        mx = max(abs(x) for x in cells(*c))
        ex = 'full' if mx <= nline else ('noncollinear' if mx <= ntri else 'no')
        f.write(f"{c[0]} {c[1]} {c[2]} {mx} {ex} {','.join(sorted(zoo[c]))}\n")
print(len(zoo), "boards")
