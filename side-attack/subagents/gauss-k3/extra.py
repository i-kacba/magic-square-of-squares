"""Two small checks.
E1  Factorisation degrees mod l of the irreducible sextic Frobenius polynomials found on the magic plane
    (frob.py T4).  A factor of degree 4 means the Galois group contains a 4-cycle, hence is not inside
    C2 x S3, hence the degree-6 CM field has no imaginary quadratic subfield: no CM on the transcendental part.
E2  Primitive magic squares of squares modulo 2^7 and 3^3: possible values of J/3 mod 8 and mod 3
    (so that J/3 = d * square with d in {+-1, +-2} forces d = 1, i.e. k = Q(sqrt -3)).
"""
from lib import *

def degrees_mod(ci, l):
    """degrees of irreducible factors of the monic integer polynomial ci (highest first) over F_l (squarefree case)."""
    f = [c % l for c in ci]
    def strip(z):
        i = 0
        while i < len(z) and z[i] == 0: i += 1
        return z[i:]
    def rem(a, m):
        a = strip(a[:])
        inv = pow(m[0], -1, l)
        while len(a) >= len(m):
            c = a[0] * inv % l
            for i in range(len(m)):
                a[i] = (a[i] - c * m[i]) % l
            a = strip(a)
        return a
    def mul(a, b, m):
        if not a or not b: return []
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % l
        return rem(r, m)
    def gcd(a, b):
        a, b = strip(a[:]), strip(b[:])
        while b:
            a, b = b, rem(a, b)
        inv = pow(a[0], -1, l)
        return [c * inv % l for c in a]
    def divide(a, b):
        a = a[:]; q = []
        inv = pow(b[0], -1, l)
        while len(a) >= len(b):
            c = a[0] * inv % l; q.append(c)
            for i in range(len(b)):
                a[i] = (a[i] - c * b[i]) % l
            a.pop(0)
        return q
    def sub(a, b):
        n = max(len(a), len(b))
        a = [0] * (n - len(a)) + a; b = [0] * (n - len(b)) + b
        return strip([(x - y) % l for x, y in zip(a, b)])
    out = []
    g = f
    cur = rem([1, 0], g)
    d = 0
    while len(g) - 1 > 0:
        d += 1
        if 2 * d > len(g) - 1:
            out.append(len(g) - 1); break
        # cur <- cur^l mod g
        e = l; base = cur; res = [1]
        while e:
            if e & 1: res = mul(res, base, g)
            base = mul(base, base, g); e >>= 1
        cur = res
        h = gcd(g, sub(cur, [1, 0]))
        if len(h) > 1:
            out += [d] * ((len(h) - 1) // d)
            g = divide(g, h)
            cur = rem(cur, g) if len(g) > 1 else []
    return sorted(out)

print('E1: factor degrees of irreducible Frobenius polynomials on the magic plane')
polys = {'p=19 (15,7,9)': [1, -2, 247, 1444, 89167, -260642, 47045881],
         'p=23 (6,4,5)': [1, -26, 1311, -23276, 693519, -7275866, 148035889]}
for name, ci in polys.items():
    pats = {}
    for l in [q for q in range(5, 400) if all(q % r for r in range(2, int(q ** .5) + 1))]:
        if l in (19, 23):
            continue
        d = tuple(degrees_mod(ci, l))
        if sum(d) != 6:
            continue        # l divides the discriminant
        pats.setdefault(d, []).append(l)
    print(f'   {name}: patterns ' + ', '.join(f'{k}: {len(v)} primes (e.g. l={v[0]})' for k, v in sorted(pats.items())))
    print('      contains a 4-cycle type:', any(4 in k for k in pats))

print('E2: J/3 for primitive magic squares of squares, 2-adically and 3-adically')
def squares_mod(M):
    return {x * x % M for x in range(M)}
for M, name in ((128, '2^7'), (27, '3^3')):
    sq = squares_mod(M)
    vals = set(); n = 0; cong = set()
    for m in range(M):
        if m not in sq: continue
        for a in range(M):
            for b in range(M):
                ent = [(m + i * a + j * b) % M for i in (-1, 0, 1) for j in (-1, 0, 1)]
                if all(e in sq for e in ent):
                    pp = 2 if M == 128 else 3
                    if m % pp == 0 and a % pp == 0 and b % pp == 0:
                        continue
                    n += 1
                    J = J_magic(m, a, b)
                    cong.add((m % pp != 0, a % (8 if pp == 2 else 3), b % (8 if pp == 2 else 3)))
                    if pp == 2:
                        vals.add(J % 16)
                    else:
                        vals.add(J % 27)
    print(f'   mod {name}: {n} primitive residue classes; (m unit, a mod, b mod) = {sorted(cong)}; J mod {"16" if M == 128 else "27"} in {sorted(vals)}')
