"""Check the mod-19 bucket identity of sec:rarity on a few centers by brute force."""
from math import isqrt
from collections import Counter
from itertools import product

P = 19
SQ = {x * x % P for x in range(P)}


def full_offsets(e):
    out = set()
    for X in range(1, e):
        Y2 = e * e - X * X
        Y = isqrt(Y2)
        if Y * Y == Y2 and 0 < Y < X:
            out.add(2 * X * Y)
    return out


def buckets_brute(e):
    inv = pow(e * e, -1, P)
    c = Counter()
    for d in full_offsets(e):
        u = d * inv % P
        u = min(u, P - u)
        c[u] += 1
    return c


def mul(z, w):
    return ((z[0] * w[0] - z[1] * w[1]) % P, (z[0] * w[1] + z[1] * w[0]) % P)


def pw(z, n):
    r = (1, 0)
    if n < 0:
        z = (z[0], (-z[1]) % P)  # inverse = conjugate on the norm-one group
        n = -n
    for _ in range(n):
        r = mul(r, z)
    return r


def gaussian_prime(p):
    for a in range(1, isqrt(p) + 1):
        b2 = p - a * a
        b = isqrt(b2)
        if b * b == b2:
            return a, b


def buckets_group(fact):
    # w/e = prod (pi/pibar)^j ; class of Im((w/e)^2) up to sign
    gens = []
    for p, a in fact:
        x, y = gaussian_prime(p)
        n = pow(x * x + y * y, -1, P)
        g = ((x * x - y * y) * n % P, 2 * x * y * n % P)  # pi/pibar = pi^2/p
        gens.append((g, a))
    c = Counter()
    for js in product(*[range(-a, a + 1) for _, a in gens]):
        if all(j == 0 for j in js):
            continue
        z = (1, 0)
        for (g, _), j in zip(gens, js):
            z = mul(z, pw(g, j))
        s = mul(z, z)
        u = s[1]  # Im((w/e)^2)
        u = min(u, P - u)
        c[u] += 1
    return Counter({k: v // 2 for k, v in c.items()})


for fact in ([(5, 1), (13, 1), (17, 1)], [(5, 2), (13, 1), (37, 1)], [(29, 1), (41, 1), (53, 1), (5, 1)], [(13, 3), (17, 1)]):
    e = 1
    for p, a in fact:
        e *= p ** a
    b1, b2 = buckets_brute(e), buckets_group(fact)
    print(e, dict(sorted(b1.items())), dict(sorted(b2.items())), b1 == b2, set(b1) <= {0, 3, 4})
