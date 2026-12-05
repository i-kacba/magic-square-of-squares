"""Two upper-cover local branches with the same three Gaussian endpoint signs."""

from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def power_unit(n, d, p, k):
    return n % p and d % p and pow(n * pow(d, -1, p) % p, (p - 1) // k, p) == 1


def admissible(p):
    # At infinity f^4*t has residue -16. At t=0, t/f^4 has residue
    # -247401/16. These tests are on the unit parts after the powers of p.
    return (
        all(power_unit(-16, c, p, 4) for c in (1309, 85, 385))
        and all(power_unit(n, d, p, 4) for n, d in
                ((-247401, 16 * 1309), (51, 85), (4851, 385)))
        and all(power_unit(n, d, p, 2) for n, d in
                ((16, 935), (-16, 238), (-16, 22), (-16, 35),
                 (5049, 935), (2499, 238), (99, 22), (-49, 35)))
    )


def hensel_root(n, p, r, digits):
    mod = p
    assert (r * r - n) % mod == 0
    for _ in range(digits - 1):
        next_mod = mod * p
        r = (r - (r * r - n) * pow(2 * r, -1, next_mod)) % next_mod
        assert (r * r - n) % next_mod == 0
        mod = next_mod
    return r


def unit_part(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n % p


def local_data(p):
    modulus = p**10
    i = next(r for r in range(p) if r*r % p == p - 1)
    r2 = next(r for r in range(p) if r*r % p == 2)
    a, b = 12*p*p + 1, 12*p*p - 1
    m = (5*p)**2
    roots = [
        (hensel_root(m + d, p, x, 10), hensel_root(m - d, p, y, 10))
        for d, x, y in ((a, 1, i), (b, i, 1), (a - b, r2, i*r2 % p))
    ]
    for flip in (1, -1):
        (xa, ya), (xb, yb), (xw, yw) = roots
        xb, yb = flip*xb, flip*yb
        signs = tuple((y + i*x) % p == 0 for x, y in ((xa, ya), (xb, yb), (xw, yw)))
        A, B, C = xw*yw, 2*ya*yb, 2*xa*xb
        # These are f^4 times (t, t+51, t+4851).
        t, s, u = ((A+B)*(A+C), (A+B)*(B+C), (A+C)*(B+C))
        t, s, u = (value % modulus for value in (t, s, u))
        assert (s - t - 51*p**4) % modulus == 0
        assert (u - t - 4851*p**4) % modulus == 0
        for n, d in zip((t, s, u), (1309, 85, 385)):
            val, unit = unit_part(n, p)
            assert (val - 4) % 4 == 0 and power_unit(unit, d, p, 4)
        factors = tuple(n % modulus for n in (5049*p**4-t, t+2499*p**4, t+99*p**4, t-49*p**4))
        for n, d in zip(factors, (935, 238, 22, 35)):
            val, unit = unit_part(n, p)
            assert (val - 4) % 2 == 0 and power_unit(unit, d, p, 2)
        print(f"p={p}, i={i}, sqrt(2)={r2}, flip={flip:+}, "
              f"zero components={signs}, paired signs={((B-A)%p == 0, (C-A)%p == 0)}, "
              f"branch valuation triple={tuple(unit_part(n, p)[0]-4 for n in (t, s, u))}")


p = next(p for p in range(17, 200_000, 8) if prime(p) and admissible(p))
local_data(p)
