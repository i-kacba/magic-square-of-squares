"""Summarise twisted boards (m, s sqrt d, t sqrt d) from tzoo output.

Input lines: d m S2 T2 csq   with S2 = 2s, T2 = 2t (doubled offsets).
Classes are taken up to scaling by Q^2 u dQ^2: the key is (d, s/m, t/m) reduced.
For each class print the primitive representative, whether the centre is an F-square (full board
over F = Q(sqrt d)) and the size quantities of the rational theorems evaluated at the real
embedding sqrt d > 0 (e^2 = m, a = s sqrt d, b = t sqrt d; u^2 = smallest cell in that embedding).
usage: python3 tsummary.py data/twisted/d*.txt
"""
import sys, math, json
from fractions import Fraction as Fr
from math import gcd, isqrt


def sqf(n):
    out, p = 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p; e += 1
        if e % 2:
            out *= p
        p += 1
    return out * n


rows = {}
for f in sys.argv[1:]:
    for line in open(f):
        p = line.split()
        if len(p) != 5:
            continue
        d, m, S2, T2, csq = map(int, p)
        k = (d, Fr(S2, 2 * m), Fr(T2, 2 * m))
        if k in rows:
            continue
        g = gcd(gcd(m, S2), T2)
        rows[k] = (d, m, S2, T2, csq)

out = []
for (d, fs, ft), (d_, m, S2, T2, csq) in sorted(rows.items(), key=lambda kv: (kv[0][0], kv[1][1])):
    # primitive representative: smallest m in the class among those found (found by tzoo: m is minimal first)
    s, t = Fr(S2, 2), Fr(T2, 2)
    r = math.sqrt(d)
    a, b = float(s) * r, float(t) * r
    cells = [m + i * a + j * b for i in (-1, 0, 1) for j in (-1, 0, 1)]
    cells2 = [m + i * float(s) * (-r) + j * float(t) * (-r) for i in (-1, 0, 1) for j in (-1, 0, 1)]
    u2 = min(min(cells), min(cells2))
    e = math.sqrt(m)
    T = 2 * (e - 1) * math.sqrt(2 * e - 1)
    msf = sqf(m)
    rec = {"d": d, "m": m, "s": str(s), "t": str(t), "centre_F_square": bool(csq), "m_sqfree": msf,
           "field": f"Q(sqrt{d}, sqrt{msf})" if not csq else f"Q(sqrt{d})",
           "Z1_e7_lt_11ab2": 3.5 * math.log(m) < math.log(11) + 2 * math.log(abs(a * b)),
           "Z2_e_lt_u4": 0.5 * math.log(m) < 2 * math.log(u2),
           "Z4_steps_ge_T": min(abs(a), abs(b)) >= T,
           "min_step_over_e15": min(abs(a), abs(b)) / e ** 1.5}
    out.append(rec)
for rec in out:
    print(json.dumps(rec))
print(f"# classes: {len(out)}; full boards over F (centre F-square): {sum(r['centre_F_square'] for r in out)}", file=sys.stderr)
