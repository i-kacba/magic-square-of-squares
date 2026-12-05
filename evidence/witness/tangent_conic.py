"""Dual-conic classification for the nine projective magic-grid fields."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
import sys

from sympy import Matrix, Poly, Rational, factorint, symbols


LABELS = tuple(product((-1, 0, 1), repeat=2))
M = LABELS.index((0, 0))
L = tuple(Matrix((1, i, j)) for i, j in LABELS)
ROWS = tuple((1, i, j, i*i, i*j, j*j) for i, j in LABELS)
BRE = Matrix((180625, -41496, 138600))
S, T = symbols('s t')


def primitive(values):
    values = tuple(values)
    denominator = lcm(*(int(Rational(v).q) for v in values))
    ints = tuple(int(denominator*v) for v in values)
    divisor = gcd(*ints)
    assert divisor
    return tuple(i//divisor for i in ints) if next(i for i in ints if i) > 0 else tuple(-i//divisor for i in ints)


def dual(coefficients):
    a,b,c,d,e,f = coefficients
    return Matrix(((2*a,b,c),(b,2*d,e),(c,e,2*f)))


def key(D):
    return primitive(D)


def dihedral(D):
    orbit = []
    for exchange, a, b in product((False, True), (1, -1), (1, -1)):
        U = Matrix(((1,0,0),(0,0,a),(0,b,0))) if exchange else Matrix.diag(1,a,b)
        orbit.append(key(U*D*U.T))
    return min(orbit)


def tangencies(D):
    return tuple(i for i,l in enumerate(L) if (l.T*D*l)[0] == 0)


def parametrize(D, P=None):
    C = D.adjugate()
    if P is None:
        P = D*L[tangencies(D)[0]]
    assert (P.T*C*P)[0] == 0
    e = tuple(Matrix.eye(3).col(i) for i in range(3))
    U,V = next((u,v) for u,v in combinations(e,2) if Matrix.hstack(P,u,v).det())
    R = S*U+T*V
    forms = tuple(tuple(Poly(component,S,T).coeff_monomial(mon) for mon in (S*S,S*T,T*T))
                  for component in ((R.T*C*R)[0]*P-2*(P.T*C*R)[0]*R))
    flat = primitive(c for row in forms for c in row)
    return Matrix(3,3,flat), primitive(((P.T*C*V)[0],-(P.T*C*U)[0]))


def evaluations(forms):
    return tuple(tuple(l.T*forms) for l in L)


def squareclass(n):
    assert n
    return (1 if n > 0 else -1)*int(prod(p for p,e in factorint(abs(int(n))).items() if e%2))


def tangent_classes(D, forms):
    groups = {}
    for i, (a,b,c) in enumerate(evaluations(forms)):
        if b*b == 4*a*c:
            d = squareclass(a or c)
            groups.setdefault(d,[]).append(LABELS[i])
    assert sum(map(len,groups.values())) == len(tangencies(D))
    return groups


def sqrt_q(x):
    if x < 0:
        return None
    x = Fraction(x)
    n,d = isqrt(x.numerator),isqrt(x.denominator)
    return Rational(n,d) if n*n == x.numerator and d*d == x.denominator else None


def roots(c0,c1,c2):
    if c2 == 0:
        return [-c0/c1] if c1 else []
    d = sqrt_q(c1*c1-4*c0*c2)
    return [] if d is None else list({(-c1+d)/(2*c2),(-c1-d)/(2*c2)})


def five_tangent():
    stats = Counter()
    distinct = {}
    for ii in combinations(range(9),5):
        K = Matrix([ROWS[i] for i in ii]).nullspace()
        stats['sets'] += 1
        if len(K) != 1:
            stats['higher_nullity'] += 1
            # Every such subset must already contain a collinear triple.
            assert any(Matrix.hstack(*(L[i] for i in triple)).det()==0 for triple in combinations(ii,3))
            continue
        D = dual(K[0])
        if D.det()==0:
            stats['singular'] += 1
            continue
        stats['smooth'] += 1
        distinct.setdefault(key(D),D)
    orbits = sorted({dihedral(D) for D in distinct.values()})
    print(f'FIVE {dict(stats)} distinct={len(distinct)} dihedral_orbits={len(orbits)}')
    for k in orbits:
        D = Matrix(3,3,k)
        forms,_ = parametrize(D)
        print(f'FIVE_ORBIT D={k} tangencies={tuple(LABELS[i] for i in tangencies(D))} classes={tangent_classes(D,forms)} forms={tuple(forms)}')
    return distinct


def four_through_bremner():
    stats = Counter()
    distinct = {}
    def value(D):
        return (BRE.T*D.adjugate()*BRE)[0]
    for ii in combinations(range(9),4):
        stats['sets'] += 1
        if any(Matrix.hstack(*(L[i] for i in trip)).det()==0 for trip in combinations(ii,3)):
            stats['collinear'] += 1
            continue
        K = Matrix([ROWS[i] for i in ii]).nullspace()
        assert len(K) == 2
        E,F = map(dual,K)
        c0,c2 = value(E),value(F)
        c1 = value(E+F)-c0-c2
        if c0==c1==c2==0:
            stats['whole_pencil'] += 1
            print('WHOLE_PENCIL',tuple(LABELS[i] for i in ii),key(E),key(F))
            continue
        candidates = [E+u*F for u in roots(c0,c1,c2)]
        if c2==0:
            candidates.append(F)
        for D in candidates:
            assert value(D)==0
            stats['rational_projective_roots'] += 1
            if D.det()==0:
                stats['singular_roots'] += 1
                continue
            distinct.setdefault(key(D),D)
    print(f'FOUR_BREMNER {dict(stats)} distinct={len(distinct)}')
    for k,D in sorted(distinct.items()):
        forms,seed = parametrize(D,BRE)
        gs = tangent_classes(D,forms)
        print(f'FOUR_CANDIDATE D={k} classes={gs} {seed=} forms={tuple(forms)}')
    return distinct


def qeval(f, s, t):
    return f[0]*s*s+f[1]*s*t+f[2]*t*t


def genus(fields):
    factors = {}
    for mask, f in enumerate(fields):
        g = Poly(qeval(f,1,T),T)
        for atom,power in g.factor_list()[1]:
            if power%2:
                token = tuple(atom.monic().all_coeffs())
                degree,bits = factors.get(token,(atom.degree(),0))
                factors[token]=(degree,bits^(1 << mask))
        if g.degree()%2:
            degree,bits = factors.get(('infinity',),(1,0))
            factors[('infinity',)]=(degree,bits^(1 << mask))
    pivots = {}
    for degree,bits in factors.values():
        while bits:
            i = bits.bit_length()
            if i not in pivots:
                pivots[i] = bits
                break
            bits ^= pivots[i]
    branches = sum(degree for degree,bits in factors.values() if bits)
    rank = len(pivots)
    return int(1+Rational(2)**(rank-2)*(branches-4))


def rebase(forms, seed):
    p,q = map(int,seed)
    if not p:
        forms = tuple(tuple(reversed(f)) for f in forms)
        p,q = q,p
    scale = qeval(forms[M],p,q)/BRE[0]
    assert sqrt_q(scale) is not None and scale != 0
    # (s,t)=(p*u,q*u+v) takes (1,0) to Bremner.
    return tuple((qeval(f,p,q)/scale,(p*f[1]+2*q*f[2])/scale,f[2]/scale) for f in forms)


def quartic_step(f,g):
    r = sqrt_q(f[0])
    assert r not in (0,None)
    slope = f[1]/(2*r)+T
    s,t = slope*slope-f[2], f[1]-2*r*slope
    quartic = Poly(qeval(g,s,t),T)
    y = sqrt_q(quartic.nth(0))
    assert y not in (0,None)
    l = quartic.nth(1)/(2*y)
    a = (quartic.nth(2)-l*l)/(2*y)
    cubic = quartic.nth(3)-2*l*a
    fourth = quartic.nth(4)-a*a
    if not fourth or not cubic:
        return None
    tau = -cubic/fourth
    sv,tv = s.subs(T,tau),t.subs(T,tau)
    assert quartic.eval(tau)==(y+l*tau+a*tau*tau)**2
    assert sqrt_q(qeval(f,sv,tv)) is not None
    return tau,sv,tv


def orbit_pair(a,b):
    return tuple(sorted((abs(a),abs(b))))


def on_previous_pencil(a,b):
    a0,b0 = BRE[1]/BRE[0],BRE[2]/BRE[0]
    directions = ((1,0),(1,-1),(41496,42025),(139129,138600))
    return any(d*(v*sv-b0)==e*(u*su-a0) for u,v in ((a,b),(b,a))
               for su,sv in product((-1,1), repeat=2) for d,e in directions)


def board(a,b):
    # Here a,b are the offsets relative to M=1.
    values = ((1+a,1-a-b,1+b),(1-a+b,Rational(1),1+a-b),(1-b,1+a+b,1-a))
    roots = [r for line in values for z in line if (r:=sqrt_q(z)) is not None]
    e = lcm(*(int(r.q) for r in roots))
    if any((z*e*e).q>1 for line in values for z in line):
        e = lcm(e,int(a.q),int(b.q))
    grid = tuple(tuple(int(z*e*e) for z in row) for row in values)
    assert all(z*e*e == n for row,line in zip(values,grid) for z,n in zip(row,line))
    lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums == (3*e*e,)*8
    return e,grid,sums


def explore(candidates):
    seed_squares = {i for i,l in enumerate(L) if sqrt_q((l.T*BRE)[0]) is not None}
    seed_orbit = orbit_pair(BRE[1]/BRE[0],BRE[2]/BRE[0])
    totals, all_seven_genus, pairs_genus = Counter(), Counter(), Counter()
    seen = set()
    best = None
    for k,D in sorted(candidates.items()):
        forms,seed = parametrize(D,BRE)
        fields = rebase(evaluations(forms),seed)
        tangent = set(tangencies(D))
        assert tangent <= seed_squares
        residual = sorted(seed_squares-tangent)
        assert all(fields[i][0]==(L[i].T*BRE)[0] for i in range(9))
        all_seven_genus[genus([fields[i] for i in residual])] += 1
        for i,j in combinations(residual,2):
            if M not in tangent and M not in (i,j):
                continue
            pairs_genus[genus((fields[i],fields[j]))] += 1
            for ii,jj in ((i,j),(j,i)):
                totals['steps'] += 1
                result = quartic_step(fields[ii],fields[jj])
                if result is None:
                    totals['stalled'] += 1
                    continue
                tau,s,t = result
                values = tuple(qeval(f,s,t) for f in fields)
                if values[M] == 0:
                    totals['center_zero'] += 1
                    continue
                assert sqrt_q(values[M]) is not None
                a = (values[LABELS.index((1,0))]-values[M])/values[M]
                b = (values[LABELS.index((0,1))]-values[M])/values[M]
                offsets = orbit_pair(a,b)
                if abs(a)+abs(b)>=1:
                    totals['nonpositive'] += 1
                    continue
                if a*b==0 or offsets[0]==offsets[1] or offsets[1]==2*offsets[0]:
                    totals['collision'] += 1
                    continue
                if offsets == seed_orbit:
                    totals['seed_orbit'] += 1
                    continue
                if offsets in seen:
                    totals['duplicate'] += 1
                    continue
                seen.add(offsets)
                totals['on_previous_pencil'] += on_previous_pencil(a,b)
                totals['center_root_at_most_10^15'] += board(a,b)[0] <= 10**15
                mask = tuple(sqrt_q(v/values[M]) is not None for v in values)
                assert all(mask[i] for i in tangent | {ii,jj})
                score = sum(mask)
                totals[score] += 1
                height = max(int(abs(a.p)),int(a.q),int(abs(b.p)),int(b.q))
                rank = (score,-height)
                if best is None or rank>best[0]:
                    best = (rank,k,(ii,jj),tau,a,b,mask,fields[ii],fields[jj])
                if score>=7:
                    print('IMPROVEMENT',score,best,board(a,b),flush=True)
                if score==9:
                    print('WITNESS',board(a,b),flush=True)
                    raise SystemExit(0)
    print(f'GENUS all_seven={dict(sorted(all_seven_genus.items()))} two_residuals={dict(sorted(pairs_genus.items()))}')
    print(f'EXPERIMENT {dict(totals)}')
    print('BEST',best)
    if best is not None:
        print('BOARD',board(best[4],best[5]))


if __name__ == '__main__':
    five_tangent()
    candidates = four_through_bremner()
    if sys.argv[1:] == ['explore']:
        explore(candidates)
