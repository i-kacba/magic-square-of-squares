"""usage: python3 bigprimes.py 200000   (about 4 minutes)

Beyond the census range: single non-primitive line with a prime content p < PMAX,
and pairs of non-parallel lines with prime contents from a pool; which are everywhere
locally soluble?  (Same local tests as census.py.)"""
import sys
from core import *
from localdata import *
from census import eps_forced, gtype


def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def adm(L, p):
    if L in CENTRAL:
        return p % 4 == 1
    if L in DIAGS:
        return p % 8 == 1
    return p % 8 in (1, 7)


def twist(d):
    return board_class_vector(d, eps_forced(d))


PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
PS = [p for p in primes(PMAX) if p > 3]
els1 = {}
for L in range(8):
    for p in PS:
        if not adm(L, p):
            continue
        d = [1] * 8; d[L] = p
        if not local_report(twist(d), {L: p}):
            els1.setdefault(L, []).append(p)
for L in range(8):
    tot = sum(1 for p in PS if adm(L, p))
    lst = els1.get(L, [])
    print(f"single {LNAME[L]:6s}: admissible primes < {PMAX}: {tot}, ELS: {len(lst)}; first: {lst[:12]}")
with open("tables/single_line_els_primes.txt", "w") as f:
    f.write(f"# single non-primitive line, prime content p < {PMAX}, X_p everywhere locally soluble\n# line p\n")
    for L in range(8):
        for p in els1.get(L, []):
            f.write(f"{LNAME[L]} {p}\n")
