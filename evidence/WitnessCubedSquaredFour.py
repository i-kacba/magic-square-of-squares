"""Two-block recovery and rational secants at e=p^3*q^2*r*s."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, isqrt

from sympy import Poly, QQ, Symbol, isprime

from WitnessCubedTwoFree import cubed_parts, form, power, reconstruct, words
from WitnessFourPrimeCubedOdd import fourth_residues
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquared import MODULI, opposite_ratio, p_parts, root_own
from WitnessFourPrimeTwoSquaredSection import osculate, sqrt_core, square_lift
from WitnessQuarticOddInterior import R, primitive_form, pullback, root_set, square_core, u
from WitnessQuarticOddInteriorSearch import coefficients, completions, split_generators

import WitnessResidualFourBlock as rb

P = (5, 4)
ROWS = ((4, 0, 0, 6), (0, 3, 4, 4), (1, -1, 1, -1), (1, 1, 1, 1))
SIGNS = (1, -1, 1, 1)
ORDER = tuple(range(4))
MASK = ROWS[2]


def coeffs(p, q):
    pp, qq = cubed_parts(p), p_parts(q)
    return tuple(rb.mul(pp[j], qq[k-2]) for j, k in zip(*ROWS[:2]))


def recover(pgen, qgen, totals):
    p, q = map(rb.norm, (pgen, qgen))
    co, mask, signs = coeffs(pgen, qgen), MASK, SIGNS
    ds = rb.rational_directions(*form(co, mask, signs))
    reverse = ds is None
    if reverse:
        totals["switch elimination"] += 1
        co, mask, signs = switched(co, mask, signs)
        ds = rb.rational_directions(*form(co, mask, signs))
    assert ds is not None, (pgen, qgen)
    if ds:
        totals["rational fibres"] += 1
        totals["rational directions"] += len(ds)
    for direction in ds:
        for z, r, w, s in completions(co, mask, signs, direction, totals):
            grid, roots = reconstruct(co, mask, signs, z, w, p**3*q**2*r*s)
            if reverse:
                z, w, r, s = w, z, s, r
            if min(grid) > 0 and len(set(grid)) == 9:
                if len({p, q, r, s}) == 4 and all(isprime(n) for n in (p, q, r, s)):
                    print("FULL TARGET", pgen, qgen, (p, q, r, s), z, w, grid, roots, flush=True)
                else:
                    print("FULL BOARD", pgen, qgen, (p, q, r, s), z, w, grid, roots, flush=True)
                raise SystemExit(90)
            yield z, w, grid, roots


def control():
    a = (2, 1)
    for qgen, r, s in ((a, power(a, 3), power(a, 5)),
                       (power(rb.star(a), 6), power(rb.star(a), 25), power(a, 12))):
        z, w = rb.fourth(r), rb.fourth(s)
        got = next((e for e in recover(a, qgen, Counter()) if e[:2] == (z, w)), None)
        assert got is not None
        _, _, grid, roots = got
        assert min(grid) > 0 and len(set(grid)) == 3
        print("CONTROL", a, qgen, "R^4", z, "S^4", w, "roots", roots,
              "line sum", sum(grid[:3]), flush=True)
    print("PROFILE", ROWS, SIGNS, "reduced determinant", rank_det(ROWS), flush=True)


def section(p):
    pp = cubed_parts(p)
    cols = tuple(rb.mul(pp[j], rb.mul(power((R.one, u), k), power((R.one, -u), 4-k)))
                 for j, k in zip(*ROWS[:2]))
    content, (a, b, c) = primitive_form(form(cols, MASK, SIGNS))
    delta = b*b-4*a*c
    core, factors = square_core(delta)
    gaussian, _ = square_core(pullback(delta)*((1-u*u) if delta.degree()%2 else 1))
    exceptional = root_set(content) | root_set(delta) | root_set(a)
    print("SECTION", p, "content", content, "factors", tuple((f.degree(), n) for f, n in factors),
          "core", core, "lift degree", gaussian.degree(), "exceptional", sorted(exceptional), flush=True)
    return coefficients(core), exceptional


def half_angle(z, n):
    return Fraction(z[1], n+z[0])


def seeds(p):
    x = rb.fourth(p)
    n = rb.norm(p)**2
    q_anchor = power(rb.star(p), 6)
    return tuple(half_angle(rb.mul(x, k), n) for k in ((1, 0), (0, 1), (-1, 0), (0, -1))) + (
        half_angle(rb.fourth(q_anchor), rb.norm(q_anchor)**2),)


def secant(poly, conditions):
    """Match signed square roots and their derivatives at two distinct points."""
    x = Symbol("x")
    curve = Poly.from_list(poly[::-1], x, domain=QQ)
    basis = Poly(1, x, domain=QQ)
    interp = Poly(0, x, domain=QQ)
    for t, order, sign in conditions:
        v = sqrt_core(poly, t)
        assert v
        terms = [v*sign]
        for k in range(order):
            if k:
                tay = curve.diff((x, k)).eval(t)/factorial(k)
                terms.append((tay-sum(terms[i]*terms[k-i] for i in range(1, k)))/(2*terms[0]))
            value = interp.diff((x, k)).eval(t)/factorial(k)
            pivot = basis.diff((x, k)).eval(t)/factorial(k)
            interp += basis*((terms[k]-value)/pivot)
            basis *= Poly(x-t, x, domain=QQ)
    residual = (interp**2-curve).exquo(basis)
    assert not residual.is_zero
    pts = {Fraction(int(a.p), int(a.q)) for a in residual.ground_roots()}
    assert all(sqrt_core(poly, t) is not None for t in pts)
    print("SECANT", conditions, "residual degree", residual.degree(), "roots", sorted(pts), flush=True)
    return pts


def construct():
    poly, exceptional = section(P)
    anchor = seeds(P)
    assert all(sqrt_core(poly, t) for t in anchor)
    print("ANCHORS", tuple((t, sqrt_core(poly, t)) for t in anchor), flush=True)
    pts = set(anchor)
    pts.update(osculate(poly, anchor[0]))
    pts.update(osculate(poly, anchor[-1]))
    for j in (1, 2, 4):
        for sign in (-1, 1):
            order = (len(poly)+1)//2
            pts.update(secant(poly, ((anchor[0], order//2, 1),
                                     (anchor[j], order-order//2, sign))))
    totals = Counter()
    for t in sorted(pts | exceptional):
        for qgen in square_lift(t, totals):
            if rb.norm(qgen) == rb.norm(P):
                totals["same prime"] += 1
                continue
            print("CONSTRUCTED PRIME Q", t, qgen, rb.norm(qgen), flush=True)
            list(recover(P, qgen, totals))
    print("CONSTRUCTED", sorted(pts), "new", sorted(pts-set(anchor)), dict(totals), flush=True)


def local_centres(P, Q):
    p, q = rb.norm(P), rb.norm(Q)
    if p%8 != 1 or q%8 != 1 or pow(q, (p-1)//2, p) != 1:
        return None
    ip, iq = root_own(P), root_own(Q)
    l, m = opposite_ratio(Q, p, ip), opposite_ratio(P, q, iq)
    U, V = -pow(l, -2, p*p) % (p*p), pow(l, -8, p*p)
    A, B = pow(m, 12, q*q), -pow(m, -8, q*q) % (q*q)
    assert all(pow(x, (n-1)//4, n) == 1 for n, x in ((p,U),(p,V),(q,A),(q,B)))
    for n,i,X,Y,at_p in ((p,ip,U,V,True),(q,iq,A,B,False)):
        v = []
        modulus = n*n
        for C,h,k in zip(coeffs(P,Q),MASK,SIGNS):
            plus, minus = C[0]+i*C[1], C[0]-i*C[1]
            v.append(k*(plus*(X if h==1 else 1)*Y-minus*(X if h==-1 else 1))%modulus)
        a,b,c,d = v
        assert (c-a-b)%modulus == (d-a+b)%modulus == 0, (n,at_p,P,Q,v)
    return (p,ip,U,V),(q,iq,A,B)


def local_direction(co, m, table):
    for z in table:
        f, h = rb.signed_errors(words(co,MASK,z),ORDER,SIGNS)
        if rb.area(f,h)%m:
            continue
        for w in table:
            if rb.mul(w,f)[1]%m == rb.mul(w,h)[1]%m == 0:
                return z,w
    return None


def real_noncolliding(co):
    A,B,C = form(co,MASK,SIGNS)
    d = B*B-4*A*C
    if not C or d <= 0 or isqrt(d)**2 == d:
        return False

    def tests(y):
        vs = tuple(rb.scale(z,s) for z,s in zip(words(co,MASK,(1,y)),SIGNS))
        f,_ = rb.signed_errors(vs,ORDER,(1,1,1,1))
        re,im = zip(*(rb.mul(rb.star(f),v) for v in vs))
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k == A*m and C*l == B*m:
            return False
    return True


def scan(upper):
    totals = Counter()
    table = {m:fourth_residues(m) for m in MODULI}
    fixture = False
    for Q,q in split_generators(upper):
        if q == rb.norm(P):
            continue
        totals["prime Q"] += 1
        local = local_centres(P,Q)
        if local is None:
            continue
        totals["both interior primes"] += 1
        co = coeffs(P,Q)
        if not fixture:
            tests = {m:local_direction(co,m,d) for m,d in table.items() if m != q}
            if all(tests.values()) and real_noncolliding(co):
                quad = form(co,MASK,SIGNS)
                d = quad[1]**2-4*quad[0]*quad[2]
                cert = [(m,tuple(k%m for k in quad)) for m in range(3,132,4)
                        if isprime(m) and quad[0]%m and pow(d% m,(m-1)//2,m) == m-1]
                fixture = True
                print("LIVE", P,Q,local,"other moduli",tests,"obstructions",cert,
                      "quadratic",quad, flush=True)
        for z,w,grid,roots in recover(P,Q,totals):
            print("DEGENERATE",P,Q,z,w,grid,roots,flush=True)
    print("SCAN", P, (2,upper), dict(totals), flush=True)


if __name__ == "__main__":
    from sys import argv
    if argv[1] == "construct":
        control()
        construct()
    else:
        scan(int(argv[1]))
