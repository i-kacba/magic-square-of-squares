"""Balanced degree-two divisor experiments on the interpolation sextics."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import sys

from sympy import Matrix, Poly
import double_seed as ds
import quadratic_interpolation as qi
from center_first import square_q


CURVES_PER_PAIRING = 4
T = qi.tc.T


def polynomial(fields):
    result = Poly(1,T,domain='QQ')
    for c,b,a in fields:
        result *= Poly(c+b*T+a*T*T,T,domain='QQ')
    return result


def coefficient_height(G):
    return max(max(abs(int(c.p)),int(c.q)).bit_length() for c in G.all_coeffs())


def choose_conics(selected):
    groups = {}
    checked = Counter()
    for tag,rec in selected:
        fields,residual = rec[8],rec[10]
        assert len(residual)==3
        parts = tuple(fields[i] for i in residual)
        G = polynomial(parts)
        shape = (G.degree(),G.gcd(G.diff()).degree())
        checked[shape] += 1
        if shape != (6,0):
            continue
        scale = G.nth(0)
        assert square_q(Q(scale)) and square_q(Q(G.eval(1))) and scale>0
        G = G.mul_ground(1/scale)
        order = coefficient_height(G),rec[0]
        groups.setdefault(tag,[]).append((order,rec,G))
    print('SHAPES degree_and_gcd',dict(checked),flush=True)
    return [(tag,rec,G) for tag,rows in sorted(groups.items()) for _,rec,G in sorted(rows)[:CURVES_PER_PAIRING]]


def reduce(G,u,h):
    w = (G-h*h).exquo(u)
    assert 0<=w.degree()<=2 and not w.is_zero
    w = w.monic()
    v = (-h).rem(w)
    assert (G-v*v).rem(w).is_zero
    return w,v


def interpolate(G,n,m,sign):
    # Multiply the endpoint factors to total degree n. Match the
    # chosen local square-root series by the Chinese remainder theorem.
    mods,series = [],[]
    for x,k,y in ((0,m,Q(1)),(1,n-m,sign*ds.rational_root(Q(G.eval(1))))):
        local = [y]
        derivative,fact = G,1
        for i in range(1,k):
            derivative = derivative.diff()
            fact *= i
            previous = sum(local[j]*local[i-j] for j in range(1,i))
            local.append((Q(derivative.eval(x))/fact-previous)/(2*y))
        mods.append(Poly((T-x)**k,T,domain='QQ'))
        series.append(Poly(sum(v*(T-x)**j for j,v in enumerate(local)),T,domain='QQ'))
    u,v = mods
    f,g = series
    return u*v,f+u*((g-f)*u.invert(v)).rem(v)


def hermite(G,m,sign):
    u,h = interpolate(G,4,m,sign)
    assert h.degree()<=3
    return reduce(G,u,h),h


def add(G,D,E,counts):
    u,v = D
    q,r = E
    if D==E:
        divisor = v.mul_ground(2)
        if divisor.gcd(u).degree():
            counts['noninvertible_double'] += 1
            return None
        h = v+u*((G-v*v).exquo(u)*divisor.invert(u)).rem(u)
    else:
        if u.gcd(q).degree():
            counts['overlap_skipped'] += 1
            return None
        h = v+u*((r-v)*u.invert(q)).rem(q)
    return reduce(G,u*q,h)


def split(u):
    if not u.degree():
        return (),None
    if u.degree()==1:
        return (Q(-u.nth(0)),),None
    b,c = Q(u.nth(1)),Q(u.nth(0))
    disc = b*b-4*c
    root = qi.root_if_square(disc)
    if root is None:
        return (),disc
    roots = {(-b-root)/2,(-b+root)/2}
    return tuple(sorted(roots)),disc


def quadratic_norm(field,u):
    # Norm of c + b*t + a*t² in the monic quadratic algebra of u.
    c,b,a = field
    trace,product = Q(-u.nth(1)),Q(u.nth(0))
    c,b = c-a*product,b+a*trace
    return c*c+c*b*trace+b*b*product


def higher_contact(G,k,m,sign):
    # dim L(kI) = 2k-1. Force 2k-2 contacts and read the residual
    # divisor of h - gY. CRT reduces the constraints to a small matrix.
    endpoints,local = interpolate(G,2*k-2,m,sign)
    basis = [Poly(T**i,T,domain='QQ') for i in range(k-2)]
    remainders = [(b*local).rem(endpoints) for b in basis]
    constraints = Matrix([[r.nth(j) for r in remainders] for j in range(k+1,2*k-2)])
    solutions = constraints.nullspace()
    if len(solutions)!=1:
        return None
    vector = solutions[0]
    g = sum(b.mul_ground(c) for b,c in zip(basis,vector))
    h = (g*local).rem(endpoints)
    assert h.degree()<=k and g.degree()<=k-3
    residual = (G*g*g-h*h).exquo(endpoints)
    assert not residual.is_zero and 0<=residual.degree()<=2
    return residual.monic(),h,g


def lift_curve(tag,rec,G,counts,known,seen):
    _,p,r,_,_,_,A,B,fields,_,residual,_ = rec
    parts = tuple(fields[i] for i in residual)
    leading = Q(G.LC())
    counts['rational_infinity_points'] += 2*square_q(leading)
    branch = {r for f in parts for r in qi.branches(f) if isinstance(r,Q)}
    assert all(G.eval(r)==0 for r in branch)
    counts['rational_branch_points'] += len(branch)
    history = {}
    best,obstruction = None,None
    def test(name,u,v,g=None,hermite_polynomial=None):
        nonlocal best,obstruction
        counts['divisor_trials'] += 1
        counts[('method',name[0],name[1] if name[0]=='contact' else None)] += 1
        counts[f'residual_degree_{u.degree()}'] += 1
        if u.degree()==2:
            for f in parts:
                norm = quadratic_norm(f,u)
                assert square_q(norm)
                counts['individual_square_norms'] += 1
        params,discriminant = split(u)
        if u.degree()==2 and not params:
            counts['nonsplit_degree_two'] += 1
            if name[0]=='Hermite':
                weight = qi.ds.height(p)+qi.ds.height(r)
                control = weight,tag,rec,name,u,hermite_polynomial,discriminant
                if obstruction is None or weight<obstruction[0]:
                    obstruction = control
        for t in params:
            if g is None:
                y = Q(v.eval(t))
            elif g.eval(t):
                y = Q(v.eval(t)/g.eval(t))
            else:
                assert v.eval(t)==0
                y = qi.root_if_square(Q(G.eval(t)))
                if y is None:
                    counts['spurious_common_zero'] += 1
                    continue
                counts['common_zero_with_lift'] += 1
            assert y*y == G.eval(t)
            counts['finite_points'] += 1
            if t in history:
                counts['parameter_repetitions'] += 1
                continue
            history[t] = name
            a,b = qi.evaluate(A,t),qi.evaluate(B,t)
            tests = tuple(square_q(qi.evaluate(f,t)) for f in parts)
            values = ds.cells(a,b)
            assert values==tuple(qi.evaluate(f,t) for f in fields)
            score = 1+sum(map(square_q,values))
            if t in (0,1):
                assert all(tests) and score==6 and ds.positive_distinct(a,b)
                counts['seed_parameters'] += 1
                continue
            counts['new_nonseed_parameters'] += 1
            if not all(tests):
                counts['failed_individual_lift'] += 1
            if not ds.positive_distinct(a,b):
                counts['nonpositive_or_collision'] += 1
                continue
            key = ds.orbit(a,b)
            if key in known or key in seen:
                counts['known_grid'] += 1
                continue
            seen.add(key)
            counts[score] += 1
            item = (score,-ds.height((a,b))),tag,rec,name,t,a,b
            if best is None or item[0]>best[0]:
                best = item
            if score>=7:
                print('IMPROVEMENT',item,ds.integer_board(a,b),flush=True)
            if score==9:
                print('WITNESS',ds.integer_board(a,b),flush=True)
                raise SystemExit(0)
    base = []
    for m,sign in contacts(4):
        D,h = hermite(G,m,sign)
        test(('Hermite',m,sign),*D,hermite_polynomial=h)
        if D[0].degree()==2:
            base.append(((m,sign),D))
    def try_add(name,D,E):
        result = add(G,D,E,counts)
        if result is not None:
            test(name,*result)

    for name,D in base:
        try_add(('double',name),D,D)
    for (pname,D),(qname,E) in combinations(base,2):
        try_add(('sum',pname,qname),D,E)
        try_add(('difference',pname,qname),D,(E[0],-E[1]))
    for k in (4,5):
        for m,sign in contacts(2*k-2):
            trial = higher_contact(G,k,m,sign)
            if trial is None:
                counts['higher_contact_nonunique'] += 1
                continue
            test(('contact',k,m,sign),*trial)
    return best,obstruction


def contacts(n):
    return ((m,sign) for m in range(1,n) for sign in (-1,1))


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    seeds = ds.catalogue()
    selected = choose_conics(qi.census(qi.pairs(seeds)))
    print('SELECTED',dict(Counter(tag for tag,_,_ in selected)),flush=True)
    known = {p for p,_ in seeds}|{ds.orbit(*ds.BRE)}
    counts,seen = Counter(),set()
    best,obstruction = None,None
    for tag,rec,G in selected:
        local,test = lift_curve(tag,rec,G,counts,known,seen)
        if local is not None and (best is None or local[0]>best[0]):
            best = local
        if test is not None and (obstruction is None or test[0]<obstruction[0]):
            obstruction = test
    print('RESULT',dict(counts),flush=True)
    if best is not None:
        print('BEST',best)
        print('BOARD',ds.integer_board(best[5],best[6]))
    if obstruction is not None:
        _,tag,rec,name,u,h,disc = obstruction
        print('OBSTRUCTION',tag,'roots',rec[-1],'chosen',rec[3:6],'residual',rec[10],name)
        print('SEEDS',rec[1:3])
        print('H_COEFFS',tuple(h.nth(i) for i in range(4)))
        print('MUMFORD_U_COEFFS',tuple(u.nth(i) for i in range(3)))
        print('DISCRIMINANT_SIGN',(disc>0)-(disc<0))
        for modulus in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
            a,b = disc.numerator,disc.denominator
            if b%modulus and a%modulus not in {(x*x*b)%modulus for x in range(modulus)}:
                print('DISCRIMINANT_RESIDUE',modulus,(a*pow(b,-1,modulus))%modulus)
                break
