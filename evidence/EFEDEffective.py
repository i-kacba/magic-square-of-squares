"""Exact checks for the D(-,+,+) quotient and its full-frame reduction at 7."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

from sympy import I, Poly, discriminant, expand, factor_list, resultant, symbols

k, l, w, u, x, y, T, z = symbols("k l w u x y T z")
P = -(w**3 - w)*u**4 + (w**3 + w**2 + 1)*u**3 + 2*(w**4 - 1)*u**2
P += (-w**4 - w**2 - w)*u + w - w**3
F = k*(1 - 9*k)*l**3 + (3*k**3 - 4*k**2 + 4*k + 1)*l**2
F += (3*k**3 + 20*k**2 - 4*k - 3)*l + 3*k**2 + k

pdisc = Poly(discriminant(P, u), w, modulus=7)
assert pdisc.degree() == 23 and pdisc.gcd(pdisc.diff()).degree() == 0
assert all(P.subs({w: s, u: t}) == 0 for s in (1, -1) for t in (1, -1))
print("Split D projection: degree-23 squarefree quartic discriminant modulo 7; four reciprocal fixed points.")

fdisc = Poly(discriminant(F, l), k)
H = fdisc.exquo(Poly((3*k - 1)**2, k))
assert H.degree() == 10 and fdisc.degree() == 12
assert expand(F.subs(k, Fraction(1, 3)) + Fraction(2, 3)*(l - 1)**3) == 0
assert F.diff(k).subs({k: Fraction(1, 3), l: 1}) == Fraction(32, 3)
for p in (5, 7):
    h = Poly(H, modulus=p)
    assert h.degree() == 10 and h.gcd(h.diff()).degree() == 0
    assert h.gcd(Poly(3*k - 1, k, modulus=p)).degree() == 0
print("Quotient discriminant:", fdisc.as_expr().factor())
print("Quotient has good reduction at 5 and 7, with the triple fiber smooth.")

s = (1 - x**4 - x*y)/(x**2*y)
t = (1 + x**4 - x**4*y**2)/(x**2*y)
phases = (1, -1, I, -I)
for direction in (1, I):
    allowed = []
    for xx in phases:
        for yy in phases:
            a, b = [expand(e.subs({x: xx, y: yy})/direction) for e in (s, t)]
            if a.as_real_imag()[1] % 7 == b.as_real_imag()[1] % 7 == 0:
                allowed.append((xx, yy))
    assert set(allowed) == {(j*direction, h*direction) for j in (1,-1) for h in (1,-1)}
    print("At 7, middle direction", direction, "allows (x,y) =", allowed)
print("Projected phases at 7 are (w,u) = (±1,±1).")


def count_points(p, modulus):
    """Count F over F_p[t]/modulus. Coefficients of monic modulus are ascending."""
    n = len(modulus)
    size = p**n
    vectors = [tuple((a//p**j) % p for j in range(n)) for a in range(size)]
    place = [p**j for j in range(n)]

    def mul(a, b):
        result = [0]*(2*n-1)
        for j, v in enumerate(vectors[a]):
            for h, w_ in enumerate(vectors[b]):
                result[j+h] += v*w_
        for j in range(2*n-2, n-1, -1):
            for h, v in enumerate(modulus):
                result[j-n+h] -= result[j]*v
        return sum((c % p)*d for c, d in zip(result, place))

    for generator in range(2, size+1):
        generator %= size
        powers = [1]
        g = generator
        while g != 1 and len(powers) < size-1 and g:
            powers.append(g)
            g = mul(g, generator)
        if g == 1 and len(set(powers)) == size-1:
            break
    else:
        raise AssertionError("no primitive element")
    logs = dict(zip(powers, range(size-1)))
    powers *= 2

    def times(a, b):
        return powers[logs[a]+logs[b]] if a and b else 0

    def plus(a, b):
        return sum(((c+d) % p)*j for c, d, j in zip(vectors[a], vectors[b], place))

    Fpoly = Poly(F, k, l)
    count = 0
    for a in range(size+1):
        # The value 'size' denotes infinity in this projective chart.
        ak = [1, a, times(a,a), times(times(a,a),a)] if a < size else [0,0,0,1]
        cs = [0]*4
        for (i, j), c in Fpoly.terms():
            cs[j] = plus(cs[j], times(int(c) % p, ak[i]))
        count += cs[3] == 0
        for b in range(size):
            acc = cs[3]
            for c in cs[2::-1]:
                acc = plus(times(acc,b), c)
            count += acc == 0
    return count


def extension_modulus(p, n):
    for coefficients in product(range(p), repeat=n):
        if coefficients[0] and Poly.from_list([1, *coefficients[::-1]], T, modulus=p).is_irreducible:
            return coefficients
    raise AssertionError("irreducible modulus missing")


for prime in (5, 7):
    moduli = [(0,), *(extension_modulus(prime, i) for i in range(2, 5))]
    points = [count_points(prime, f) for f in moduli]
    sums = [prime**j + 1 - n for j, n in enumerate(points, 1)]
    coef = [1]
    for j in range(1, 5):
        a = -sum(coef[j-i]*sums[i-1] for i in range(1, j+1))
        assert a % j == 0
        coef.append(a//j)
    coef += [prime**j*coef[4-j] for j in range(1, 5)]
    frobenius = Poly.from_list(coef,T)
    print(f"F_{prime}^n points:", points)
    print("Frobenius characteristic polynomial:", frobenius.as_expr())
    print("Q factorization:", [(f.as_expr(), j) for f,j in factor_list(frobenius)[1]])
    if frobenius.is_irreducible:
        rr = Poly(resultant(frobenius.as_expr(), frobenius.as_expr().subs(T,z*T), T),z)
        rr = rr.exquo(Poly((z-1)**8,z))
        print("Nonidentity root-ratio factors (degree, leading coefficient, multiplicity):",
              [(r.degree(), r.LC(), e) for r,e in factor_list(rr)[1]])

# Bounded diagnostic on the quotient. Both coordinates are projective.
disks = defaultdict(list)
bound = 20

def mod7(a, b):
    return None if b % 7 == 0 else a*pow(b, -1, 7) % 7

fp = Poly(F, k, l).terms()
for a, b in [(1,0)] + [(a,b) for b in range(1,bound+1)
                       for a in range(-bound,bound+1) if gcd(a,b) == 1]:
    cs = [sum(int(c)*a**i*b**(3-i) for (i,h),c in fp if h == j) for j in range(4)]
    values = [(1,0)] if cs[3] == 0 else []
    for f, m in factor_list(Poly.from_list(cs[::-1], l))[1]:
        if f.degree() == 1:
            r = Fraction(-int(f.TC()), int(f.LC()))
            values.append((r.numerator,r.denominator))
    for c, d in values:
        disks[(mod7(a,b),mod7(c,d))].append(((a,b),(c,d)))
print("Projective k height bounded by", bound)
for disk, ps in sorted(disks.items(), key=str):
    print(disk, ps)
assert disks[(2,0)] == [((-1,3),(0,1))]
assert disks[(None,6)] == [((1,0),(-1,1))]
assert disks[(0,3)] == [((0,1),(3,1))]
assert disks[(4,None)] == [((5,3),(-9,7)),((1,9),(1,0))]
squares = set()
for ps in disks.values():
    for (a,b), (c,d) in ps:
        if a*b*c*d:
            h = Fraction(b*c,a*d)
            squares.add(h)
            assert h < 0 or isqrt(h.numerator)**2 != h.numerator or isqrt(h.denominator)**2 != h.denominator
print("Off-boundary values of l/k:", sorted(squares), "(all nonsquares).")
