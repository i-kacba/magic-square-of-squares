"""Constructive quartic replay for a grouped squarefree five-prime profile."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt

from sympy import Poly, QQ, Symbol, isprime

from WitnessCubedSquaredFour import secant
from WitnessCubedTwoFree import form, power, reconstruct, words
from WitnessFourPrimeCubedOdd import fourth_residues, normal_associate
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquared import MODULI
from WitnessFourPrimeTwoSquaredSection import osculate, sqrt_core
from WitnessQuarticOddInteriorSearch import completions, split_generators

import WitnessResidualFourBlock as rb

ROWS = ((1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (1, 1, 1, 1))
SIGNS = (1, 1, 1, -1)
MASK = ROWS[2]
ORDER = tuple(range(4))
INPUT_PAIRS = (((2, 1), (3, 2)), ((3, 2), (4, 1)))


def grouped(P, Q):
    p, q = map(rb.norm, (P, Q))
    assert p != q and all(isprime(n) for n in (p, q))
    products = {normal_associate(rb.mul(P, Q)), normal_associate(rb.mul(P, rb.star(Q)))}
    assert len({(x, abs(y)) for x, y in products}) == 2
    for A in sorted(products | {rb.star(G) for G in products}):
        assert rb.norm(A) == p*q and gcd(*A) == 1
        yield A, (p, q)


def coeffs(A, B):
    a, b = rb.fourth(A), rb.fourth(B)
    return (rb.mul(a,b), rb.mul(a,b), rb.mul(a,rb.star(b)), rb.mul(rb.star(a),b))


def recover(A, B, factors, totals):
    a, b = map(rb.norm, (A, B))
    co, mask, sig = coeffs(A, B), MASK, SIGNS
    ds = rb.rational_directions(*form(co, mask, sig))
    reverse = ds is None
    if reverse:
        totals["switch elimination"] += 1
        co, mask, sig = switched(co, mask, sig)
        ds = rb.rational_directions(*form(co, mask, sig))
    if ds is None:
        totals["unresolved double identity"] += 1
        print("DOUBLE IDENTITY", A, B, flush=True)
        return
    if ds:
        totals["rational fibres"] += 1
        totals["rational directions"] += len(ds)
    for direction in ds:
        for z, c, w, d in completions(co, mask, sig, direction, totals):
            grid, roots = reconstruct(co, mask, sig, z, w, a*b*c*d)
            if reverse:
                z, w, c, d = w, z, d, c
            if min(grid) > 0 and len(set(grid)) == 9:
                support = (*factors, b, c, d)
                target = len(set(support)) == 5 and all(isprime(n) for n in support)
                assert a == factors[0]*factors[1]
                print("FULL TARGET" if target else "FULL BOARD", support, A, B, z, w,
                      "centre", a*b*c*d, "grid", grid, "roots", roots, flush=True)
                raise SystemExit(90)
            totals["degenerate grid"] += 1
            yield z, w, grid, roots


def rational_phase(G):
    n = rb.norm(G)**4
    x, y = rb.star(power(G, 8))
    return Fraction(x, n), Fraction(y, n)


def chart(A):
    nu = rb.scale(rational_phase(A), -1)
    a = 1-nu[0]
    l = Symbol("l")
    K2 = 1-2*a*l+2*a*l*l
    N = 1+K2-(1+l)**2
    delta = Poly(4*K2-N*N, l, domain=QQ)
    return nu, tuple(Fraction(int(c.p),int(c.q)) for c in delta.all_coeffs()[::-1]), delta


def anchors(A):
    half_chord = Fraction(power(A, 4)[0], rb.norm(A)**2)
    k = 2*half_chord
    assert k not in (-1, 0, 1)
    return {Fraction(1), *((d-1)/(d+1) for d in (k, -k)), *(1/(d-1) for d in (k, -k))}


def circle_points(nu, l, root):
    K = 1+l*(nu[0]-1), l*nu[1]
    K2 = rb.norm(K)
    N = 1+K2-(1+l)**2
    assert 4*K2-N*N == root**2
    assert K2 != 0
    return {rb.scale(rb.mul(K, (N,y)), 1/(2*K2)) for y in (root, -root)}


def prime_lift(mu, totals):
    x,y = mu
    assert x*x+y*y == 1
    if x == -1:
        direction = (0,1)
    else:
        t = y/(1+x)
        direction = t.denominator,t.numerator
    for w,n in rb.fourth_roots(direction,totals,"B"):
        if not isprime(n):
            totals["B nonprime norm"] += 1
            continue
        for z in rb.gaussian_roots(w,n*n):
            for B in rb.gaussian_roots(z,n):
                assert rational_phase(rb.star(B)) == mu
                if gcd(*B) == 1:
                    yield normal_associate(rb.star(B))


def control():
    A = (8,1)
    r, s = A, power(rb.star(A),3)
    z, w = rb.fourth(r), rb.fourth(s)
    stats = Counter()
    got = next((entry for entry in recover(A,A,(5,13),stats) if entry[:2] == (z,w)),None)
    assert got and min(got[2]) > 0 and len(set(got[2])) == 3
    nu, poly, _ = chart(A)
    assert sqrt_core(poly,Fraction(1)) == 0
    assert rational_phase(A) in circle_points(nu,Fraction(1),Fraction(0))
    print("PROFILE", ROWS, SIGNS, "reduced determinant", rank_det(ROWS), flush=True)
    print("CONTROL", A, "norm", rb.norm(A), "R^4", z, "S^4", w, "grid", got[2],
          "roots", got[3], "line sum", sum(got[2][:3]), "counts", dict(stats), flush=True)


def construct(A, factors):
    nu, poly, delta = chart(A)
    seed = anchors(A)
    assert all(sqrt_core(poly,l) is not None for l in seed)
    print("GROUPED", A, factors, "quartic degree", delta.degree(),
          "factor degrees", tuple((f.degree(), n) for f,n in delta.factor_list()[1]),
          "anchors", sorted(seed), flush=True)
    pts = set(seed)
    smooth = sorted(l for l in seed if sqrt_core(poly,l))
    for l in smooth:
        pts.update(osculate(poly,l))
    for t, u in zip(smooth[::2],smooth[1::2]):
        for sign in (-1,1):
            pts.update(secant(poly,((t,1,1),(u,2,sign))))
    totals = Counter()
    bs = set()
    for l in sorted(pts):
        root = sqrt_core(poly,l)
        assert root is not None
        for mu in circle_points(nu,l,root):
            totals["rational circle points"] += 1
            for B in set(prime_lift(mu,totals)):
                if gcd(rb.norm(B),rb.norm(A)) == 1:
                    bs.add(B)
    for B in sorted(bs):
        print("CONSTRUCTED PRIME B", A, B, rb.norm(B), flush=True)
        for z,w,grid,roots in recover(A,B,factors,totals):
            print("DEGENERATE", A, B, z, w, grid, roots, flush=True)
    print("CONSTRUCTION", A, "anchors", len(seed), "new points", sorted(pts-seed),
          "prime B", len(bs), dict(totals), flush=True)


def local_direction(co, m, table):
    for z in table:
        f,h = rb.signed_errors(words(co,MASK,z),ORDER,SIGNS)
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
        cols = tuple(rb.scale(z,s) for z,s in zip(words(co,MASK,(1,y)),SIGNS))
        f,_ = rb.signed_errors(cols,ORDER,(1,1,1,1))
        re,im = zip(*(rb.mul(rb.star(f),v) for v in cols))
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k == A*m and C*l == B*m:
            return False
    return True


@cache
def fourth_units(p):
    return {pow(x, 4, p) for x in range(1, p)}


def targets_at_group(v, p, fourths):
    u = (v-1)%p
    if u not in fourths:
        return None
    w = (1-u)*pow(v*u,-1,p)%p
    return (u,w) if w in fourths else None


def phase_at(B, A, p):
    x,y = A
    i = -x*pow(y,-1,p)%p
    assert (i*i+1)%p == (x+i*y)%p == 0
    x,y = B
    return pow((x+i*y)*pow(x-i*y,-1,p)%p,4,p)


def local_centres(A, B, factors):
    r = rb.norm(B)
    cert = []
    for p in factors:
        v = phase_at(B,A,p)
        target = targets_at_group(v,p,fourth_units(p))
        if target is None:
            return None
        cert.append((p,v,*target))
    x = phase_at(A,B,r)
    u = (x+1)%r
    if pow(u,(r-1)//4,r) != 1:
        return None
    w = -(1+u)*pow(x*u,-1,r)%r
    if pow(w,(r-1)//4,r) != 1:
        return None
    return tuple(cert)+((r,x,u,w),)


def select_pair():
    ps = sorted((n,P) for P,n in split_generators(14) if P[1]>0 and n<=149)
    eligible = [(n,P) for n,P in ps if any(targets_at_group(v,n,fourth_units(n))
                                          for v in fourth_units(n))]
    print("PRIMES ADMISSIBLE FOR GROUP", eligible, flush=True)
    bs = tuple(split_generators(48))
    tries = 0
    for (p,P),(q,Q) in combinations(eligible,2):
        tries += 1
        for A, factors in grouped(P,Q):
            for B,b in bs:
                if gcd(p*q,b) != 1:
                    continue
                loc = local_centres(A,B,factors)
                if loc and real_noncolliding(coeffs(A,B)):
                    print("SELECTED", (P,Q), "pair attempts", tries, "real", A,B,
                          "group and fixed prime targets", loc, flush=True)
                    return P,Q
    raise AssertionError("No locally surviving pair and real section in the selection range.")


def scan(pair, upper):
    table = {m:fourth_residues(m) for m in MODULI}
    fixture = False
    first_real = False
    for A,factors in grouped(*pair):
        totals = Counter()
        for B,b in split_generators(upper):
            if gcd(rb.norm(A),b) != 1:
                continue
            totals["prime B"] += 1
            centres = local_centres(A,B,factors)
            if centres is None:
                continue
            totals["local at all three fixed primes"] += 1
            co = coeffs(A,B)
            quad = form(co,MASK,SIGNS)
            d = quad[1]**2-4*quad[0]*quad[2]
            cert = [(m,tuple(k%m for k in quad)) for m in range(3,132,4)
                    if isprime(m) and quad[0]%m and pow(d%m,(m-1)//2,m) == m-1]
            print("SURVIVOR", A, B, centres, "certificates", cert, flush=True)
            if not fixture:
                real = real_noncolliding(co)
                if real and cert and not first_real:
                    first_real = True
                    print("FIRST REAL", A,B,"centres",centres,"certificate",cert, "quadratic",quad,flush=True)
                residue = {m:local_direction(co,m,d) for m,d in table.items()
                           if rb.norm(A)%m and b != m}
                if real and cert and all(residue.values()):
                    fixture = True
                    print("LIVE", A, B, "centres",centres,"local units", residue, "obstructions", cert,
                          "quadratic",quad, flush=True)
            for z,w,grid,roots in recover(A,B,factors,totals):
                print("DEGENERATE", A,B,z,w,grid,roots,flush=True)
        print("SCAN", A, factors, (2,upper), dict(totals),flush=True)


if __name__ == "__main__":
    from sys import argv
    if argv[1] == "construct":
        control()
        for pair in INPUT_PAIRS:
            for A,factors in grouped(*pair):
                construct(A,factors)
    else:
        pair = select_pair()
        for A,factors in grouped(*pair):
            construct(A,factors)
        scan(pair,int(argv[1]))
