"""Exact Gaussian, cyclotomic and Rédei character arithmetic."""

from functools import cache
from math import prod

from sympy.ntheory.residue_ntheory import sqrt_mod


def legendre(a, l):
    value = pow(int(a) % l, (l - 1) // 2, l)
    return -1 if value == l - 1 else value


@cache
def root_mod(a, l):
    return int(sqrt_mod(a, l))


def mul(z, w, d=-1, modulus=None):
    a, b = z
    c, e = w
    x, y = a * c + d * b * e, a * e + b * c
    return (x % modulus, y % modulus) if modulus else (x, y)


def power(z, n, d, l):
    value = (1, 0)
    while n:
        if n & 1:
            value = mul(value, z, d, l)
        z = mul(z, z, d, l)
        n >>= 1
    return value


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def conjugate(z):
    return (z[0], -z[1])


def primary(z):
    a, b = z
    if not a % 2:
        a, b = -b, a
    return (a, b) if (a + b) % 4 == 1 else (-a, -b)


def remainder(z, w):
    divisor = norm(w)
    a, b = mul(z, conjugate(w))
    quotient = ((a + divisor // 2) // divisor, (b + divisor // 2) // divisor)
    x, y = mul(quotient, w)
    return (z[0] - x, z[1] - y)


@cache
def gaussian_prime(l, i_l):
    z, w = (l, 0), (-i_l, 1)
    while w != (0, 0):
        z, w = w, remainder(z, w)
    assert norm(z) == l and (z[0] + i_l * z[1]) % l == 0
    return primary(z)


@cache
def gparts(parts):
    """Product of primary prime powers, keyed by rational prime and image of i."""
    z = (1, 0)
    for l, i_l, v in parts:
        prime = gaussian_prime(l, i_l)
        for _ in range(v):
            z = mul(z, prime)
    return z


def prime4(a, l, i_l):
    a %= l
    assert a
    return (1, i_l, l - 1, -i_l % l).index(pow(a, (l - 1) // 4, l))


def quartic(z, parts):
    a, b = z
    return sum(v * prime4(a + b * i_l, l, i_l) for l, i_l, v in parts) % 4


def rational_quartic(z, factors):
    a, b = z
    value = 0
    for l, v in factors:
        if l % 4 == 1:
            i_l = root_mod(-1, l)
            value += v * (prime4(a + b * i_l, l, i_l) + prime4(a - b * i_l, l, l - i_l))
        else:
            power_value = power(z, (l * l - 1) // 4, -1, l)
            value += v * ((1, 0), (0, 1), (l - 1, 0), (0, l - 1)).index(power_value)
    return value % 4


def trim_pair(px, py):
    common = {f[:2] for f in px} & {f[:2] for f in py}
    return tuple(f for f in px if f[:2] not in common), tuple(f for f in py if f[:2] not in common)


def reciprocity_sign(u, v):
    return (((norm(u) - 1) // 4) * ((norm(v) - 1) // 4)) % 2


def cross_quartic(px, py):
    px, py = trim_pair(px, py)
    x, y = gparts(px), gparts(py)
    return quartic(x, py), quartic(y, px), reciprocity_sign(x, y)


@cache
def octic_field(l, i_l, branch):
    if l % 8 == 1:
        s = root_mod(2, l)
        s = s if branch == 1 else l - s
        zeta = ((1 + i_l) * pow(s, -1, l) % l, 0)
        exponent = (l - 1) // 8
    else:
        assert l % 8 == 5
        s = None
        zeta = (0, (1 + i_l) * pow(2, -1, l) % l)
        exponent = (l * l - 1) // 8
    powers = tuple(power(zeta, j, 2, l) for j in range(8))
    assert len(set(powers)) == 8 and powers[2] == (i_l, 0)
    return s, exponent, powers


def octic(a, b, c, parts, branch=1):
    """Exponent of ζ8 for a + bi + c√2, omitting primes where it vanishes."""
    value = 0
    for l, i_l, v in parts:
        s, exponent, powers = octic_field(l, i_l, branch)
        reduced = ((a + b * i_l + c * s) % l, 0) if s is not None else ((a + b * i_l) % l, c % l)
        if reduced != (0, 0):
            value += v * powers.index(power(reduced, exponent, 2, l))
    return value % 8


def squarefree(n, factor):
    return (-1 if n < 0 else 1) * prod(l for l, v in factor[abs(n)] if v % 2)


def redei_parameters(d, a, b, factor):
    """A primitive a + b√d; return a dyadically suitable radicand and norm class."""
    value = a * a - d * b * b
    n = squarefree(value, factor)
    support = tuple(l for l, _ in factor[abs(value)])
    if d == -1:
        a, b = primary((a, b))
        if n % 8 == 1:
            assert b % 4 == 0
    elif n % 8 == 1:
        # Squares of units of Z[√2] modulo 4 are 1 and 3 + 2√2.
        if (a % 4, b % 4) not in ((1, 0), (3, 2)):
            a, b = -a, -b
        assert (a % 4, b % 4) in ((1, 0), (3, 2))
    else:
        assert n % 8 == 7
    return d, a, b, n, support


def redei(parameters, target_parts):
    """[d,n,c], keeping prime factors of t that individually meet admissibility."""
    d, a, b, n, support = parameters
    if n == 1:
        return 0
    value = 0
    for l, v in target_parts:
        if v % 2 and l % 8 == 1 and all(legendre(l, ell) == 1 for ell in support):
            r = root_mod(d, l)
            u = legendre(a + b * r, l)
            assert u != 0 and u == legendre(a - b * r, l)
            value += u == -1
    return value % 2
