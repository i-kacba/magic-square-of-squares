"""Quadratic arcs with two linearly interpolated square-root fields."""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations, product
from math import gcd, isqrt, lcm
import sys

from sympy import Poly
import double_seed as ds
import tangent_conic as tc
from center_first import square_q


PAIR_CAP = 16
CONIC_CAP = 16


def normalized_key(values):
    values = tuple(values)
    divisor = gcd(*values)
    sign = 1 if next(v for v in values if v) > 0 else -1
    return tuple(sign*v//divisor for v in values)


def conic_orbit(values):
    m,x,y,a,b,c = normalized_key(values)
    return min(normalized_key((m,u*s,v*t,d,e*s*t,f))
               for u,v,d,e,f in ((x,y,a,b,c),(y,x,c,b,a))
               for s,t in product((-1,1),repeat=2))


def old_conics():
    with redirect_stdout(StringIO()):
        catalogues = tc.five_tangent(),tc.four_through_bremner()
    result = set()
    for source in catalogues:
        for D in source.values():
            C = D.adjugate()
            coeffs = (C[0,0],2*C[0,1],2*C[0,2],C[1,1],2*C[1,2],C[2,2])
            result.add(conic_orbit(tc.primitive(coeffs)))
    return result


def pairs(seeds):
    masks = {r:tuple(i for i,v in enumerate(ds.cells(*r)) if square_q(v))
             for p,_ in seeds for r in ds.orientations(*p)}
    pools = {}
    for (p,ps),(q,qs) in combinations(seeds,2):
        tag = tuple(sorted((ps,qs)))
        for r in ds.orientations(*q):
            common = tuple(sorted(set(masks[p])&set(masks[r])))
            if len(common)>=4:
                order = (-len(common),max(ds.height(p),ds.height(r)),ds.height(p)+ds.height(r),p,r)
                pools.setdefault(tag,[]).append((order,p,r,common))
    print('PAIR_POOL', {k:len(v) for k,v in pools.items()})
    return [(tag,p,r,common) for tag,rows in sorted(pools.items())
            for _,p,r,common in sorted(rows)[:PAIR_CAP]]


def root_if_square(q):
    return Q(isqrt(q.numerator),isqrt(q.denominator)) if square_q(q) else None


def coefficients(p,r,first,second,signs):
    f0,f1 = ds.cells(*p),ds.cells(*r)
    u,v = ds.rational_root(f0[first]),ds.rational_root(f0[second])
    du,dv = (signs[0]*ds.rational_root(f1[first])-u,signs[1]*ds.rational_root(f1[second])-v)
    if not du or not dv or u*dv==v*du:
        return None
    i,j = ds.DIRECTIONS[first]
    k,l = ds.DIRECTIONS[second]
    determinant = i*l-j*k
    U,V = (u*u-1,2*u*du,du*du),(v*v-1,2*v*dv,dv*dv)
    A = tuple((l*x-j*y)/determinant for x,y in zip(U,V))
    B = tuple((i*y-k*x)/determinant for x,y in zip(U,V))
    slope = dv/du
    intercept = v-slope*u
    a,b,c = tc.primitive((slope*slope,Q(1),intercept*intercept))
    x,y,z = b-a-c,b*k-a*i,b*l-a*j
    key = conic_orbit((x*x-4*a*c,2*x*y-4*a*c*i,2*x*z-4*a*c*j,y*y,2*y*z,z*z))
    fields = tuple(tuple(Q(h==0)+i*A[h]+j*B[h] for h in range(3)) for i,j in ds.DIRECTIONS)
    return key,A,B,fields,(u,u+du,v,v+dv)


def branches(f):
    c,b,a = f
    if not a:
        return frozenset((('infinity',), -c/b)) if b else frozenset()
    discriminant = b*b-4*a*c
    if not discriminant:
        return frozenset()
    root = root_if_square(discriminant)
    if root is None:
        return frozenset((('quadratic',b/a,c/a,0),('quadratic',b/a,c/a,1)))
    return frozenset(((-b-root)/(2*a),(-b+root)/(2*a)))


def rank(branch_sets):
    columns,pivots = {},{}
    for roots in branch_sets:
        mask = 0
        for root in roots:
            mask ^= 1 << columns.setdefault(root,len(columns))
        while mask:
            i = mask.bit_length()
            if i not in pivots:
                pivots[i] = mask
                break
            mask ^= pivots[i]
    return len(pivots)


def class_ranks(fields,branch_sets):
    columns,pivots = {},{}
    constant_classes = [Q(1)]
    for f,roots in zip(fields,branch_sets):
        mask = 0
        for root in roots:
            mask ^= 1 << columns.setdefault(root,len(columns))
        value = f[0]
        while mask:
            index = mask.bit_length()
            if index not in pivots:
                pivots[index] = mask,value
                break
            pivot,factor = pivots[index]
            mask ^= pivot
            value *= factor
        if not mask and all(not square_q(value*old) for old in constant_classes):
            constant_classes += [value*old for old in constant_classes]
    return len(pivots),len(constant_classes).bit_length()-1


def census(aligned):
    old = old_conics()
    seen, counts, profiles, all_classes = set(),Counter(),Counter(),Counter()
    selected = {}
    for tag,p,r,common in aligned:
        for i,j in combinations(common,2):
            a,b = ds.DIRECTIONS[i]
            c,d = ds.DIRECTIONS[j]
            if a*d==b*c:
                continue
            for signs in product((1,-1),repeat=2):
                counts['interpolations'] += 1
                data = coefficients(p,r,i,j,signs)
                if data is None:
                    counts['straight_or_constant'] += 1
                    continue
                key,A,B,fields,start = data
                if key in old:
                    counts['old_conic'] += 1
                    continue
                if key in seen:
                    counts['duplicate_conic'] += 1
                    continue
                seen.add(key)
                root_sets = tuple(map(branches,fields))
                automatic = tuple(i for i,f in enumerate(fields) if not root_sets[i] and square_q(f[0]))
                residual = tuple(i for i in common if i not in automatic)
                rnk = rank(root_sets[i] for i in residual)
                profiles[(len(automatic),len(residual),rnk)] += 1
                all_classes[class_ranks(fields,root_sets)] += 1
                if len(residual)<2:
                    continue
                order = (-len(automatic), -(len(residual)-rnk),-len(residual), max(ds.height(p),ds.height(r)),key)
                rec = (order,p,r,i,j,signs,A,B,fields,automatic,residual,start)
                selected.setdefault(tag,[]).append(rec)
    print('CENSUS',dict(counts), 'profiles',dict(sorted(profiles.items())),flush=True)
    print('CLASS_RANKS geometric_and_constant',dict(sorted(all_classes.items())),flush=True)
    return [(tag,rec) for tag,rows in sorted(selected.items()) for rec in sorted(rows)[:CONIC_CAP]]


def evaluate(f,t):
    return f[0]+t*(f[1]+t*f[2])


def product_coeffs(f,g):
    return tuple(sum((f[i]*g[k-i] for i in range(3) if 0<=k-i<3),Q(0)) for k in range(5))


def product_steps(f,g,counts):
    G = product_coeffs(f,g)
    branch_set = branches(f)^branches(g)
    if len(branch_set)==4:
        for reverse in (False,True):
            if reverse:
                h = lambda f: (sum(f),-f[1]-2*f[2],f[2])
                H = product_coeffs(h(f),h(g))
            else:
                H = G
            y0,y1 = ds.rational_root(H[0]),ds.rational_root(sum(H))
            b = H[1]/(2*y0)
            for sign in (-1,1):
                a = sign*y1-y0-b
                constant,leading = H[2]-b*b-2*y0*a,H[4]-a*a
                if not leading:
                    counts['quartic_infinity'] += 1
                    continue
                x = constant/leading
                yield ('quartic',reverse,sign),1-x if reverse else x
        return
    polynomial = Poly(sum(g*tc.T**i for i,g in enumerate(G)),tc.T)
    square_part = Poly(1,tc.T)
    for factor,exponent in polynomial.factor_list()[1]:
        square_part *= factor**(exponent//2)
    residual = polynomial.exquo(square_part**2)
    assert residual.degree()<=2 and square_part.eval(0) and square_part.eval(1)
    if not residual.degree():
        for i in (1,2):
            yield ('constant_product',i),Q(i,3)
        return
    c,b,a = (Q(residual.nth(i)) for i in range(3))
    u,v = ds.rational_root(c),ds.rational_root(c+b+a)
    for sign,shift in product((-1,1),(-1,1)):
        slope = sign*v-u+shift
        if slope*slope==a:
            counts['conic_infinity'] += 1
            continue
        yield ('conic',sign,shift),(b-2*u*slope)/(slope*slope-a)


def explore(selected,seeds):
    known = {p for p,_ in seeds}|{ds.orbit(*ds.BRE)}
    counts = Counter()
    seen, best, best_lift = set(),None,None
    print('SELECTED',dict(Counter(tag for tag,_ in selected)),flush=True)
    for tag,rec in selected:
        _,p,r,first,second,signs,A,B,fields,automatic,residual,start = rec
        for i,j in combinations(residual,2):
            size = len(branches(fields[i])^branches(fields[j]))
            counts[f'product_branch_count_{size}'] += 1
            for step,t in product_steps(fields[i],fields[j],counts):
                counts['product_points'] += 1
                f,g = evaluate(fields[i],t),evaluate(fields[j],t)
                assert square_q(f*g)
                a,b = evaluate(A,t),evaluate(B,t)
                if abs(a)+abs(b)>=1:
                    counts['nonpositive'] += 1
                    continue
                if not ds.positive_distinct(a,b):
                    counts['collision'] += 1
                    continue
                key = ds.orbit(a,b)
                if key in known:
                    counts['known_orbit'] += 1
                    continue
                both = square_q(f) and square_q(g)
                counts['positive_both_steps'] += both
                values = ds.cells(a,b)
                score = 1+sum(map(square_q,values))
                control = (score,-ds.height((a,b))),tag,rec,(i,j),step,t,a,b,f,g
                if both and (best_lift is None or control[0]>best_lift[0]):
                    best_lift = control
                if key in seen:
                    counts['duplicate_grid'] += 1
                    continue
                seen.add(key)
                counts[score] += 1
                if best is None or control[0]>best[0]:
                    best = control
                if score>=7:
                    print('IMPROVEMENT',score,control,ds.integer_board(a,b),flush=True)
                if score==9:
                    print('WITNESS',ds.integer_board(a,b),flush=True)
                    raise SystemExit(0)
    print('RESULT',dict(counts),flush=True)
    for label,control in (('BEST',best),('BEST_LIFT',best_lift)):
        if control is not None:
            print(label,control)
            print('BOARD',ds.integer_board(control[6],control[7]))


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    seeds = ds.catalogue()
    selected = census(pairs(seeds))
    explore(selected,seeds)
