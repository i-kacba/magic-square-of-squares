"""Print the J != 0 semi-magic squares (one per symmetry class) with the 16-class data."""
import sys
from semimagic import search, analyse, J_of
Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 9000
seen = set()
n = 0
for S, X in search(Smax):
    J = J_of(X)
    if J == 0:
        continue
    key = (S, tuple(sorted(v for r in X for v in r)))
    if key in seen:
        continue
    seen.add(key)
    n += 1
    analyse(S, X)
print(n, 'classes with J != 0')
