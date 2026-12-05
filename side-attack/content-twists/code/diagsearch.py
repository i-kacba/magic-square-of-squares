"""Explicit everywhere locally soluble twists with ONE non-primitive diagonal (prime content p).

usage: python3 diagsearch.py 100000000   (about 8 minutes, numpy)

Prefilter (from the failure statistics): p = 1 mod 8, 2 a quartic residue mod p (node
condition), (p/q) = 1 for the small primes q where the diagonal unit vector is not in U_q.
Every survivor is then checked with the full local test (local_report).
"""
import sys
import numpy as np
from core import *
from localdata import *
from census import eps_forced

PMAX = int(sys.argv[1])
L = 6
# small primes q where e_L is not in U_q: computed, not assumed
ebit = 1 << ORDER.index(L)
need_qr = [q for q in BADGOOD if 0 in UP[q] and ebit not in UP[q]]
print("small primes forcing (p/q)=1:", need_qr)

sieve = np.ones(PMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(PMAX ** .5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
ps = np.nonzero(sieve)[0]
ps = ps[ps % 8 == 1]
for q in need_qr:
    qr = np.zeros(q, dtype=bool)
    qr[(np.arange(1, q) ** 2) % q] = True
    ps = ps[qr[ps % q]]
print("after Legendre prefilter:", len(ps))
out = []
for p in map(int, ps):
    if pow(2, (p - 1) // 4, p) != 1:
        continue
    d = [1] * 8; d[L] = p
    fl = local_report(board_class_vector(d, eps_forced(d)), {L: p})
    if not fl:
        out.append(p)
print(f"ELS single-diagonal twists, prime content < {PMAX}: {len(out)}")
with open("tables/middle_line_els_primes.txt", "w") as f:
    f.write(f"# single non-primitive physical middle line, prime content p < {PMAX}: X_p everywhere locally soluble\n")
    f.write("# p  p_mod_3  (p = 2 mod 3: obstructed by the Note-9 witness; p = 1 mod 3: passes the tangent-symbol family)\n")
    for p in out:
        f.write(f"{p} {p % 3}\n")
print(out[:40])
print("mod 3:", [p % 3 for p in out[:40]])
