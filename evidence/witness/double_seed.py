"""Join distinct grid orbits and lift common square fields by a cubic."""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations, product
from math import isqrt, lcm
import sys

import bremner_pencil as bp
import tangent_conic as tc
from center_first import affine_add, square_q


DIRECTIONS = bp.FORMS
BRE = (Q(bp.A0,bp.M), Q(bp.B0,bp.M))
PAIR_CAP = 12


def orbit(a,b):
    return tuple(sorted((abs(a),abs(b))))


def orientations(a,b):
    return sorted({(x*s,y*t) for x,y in ((a,b),(b,a)) for s,t in product((-1,1), repeat=2)})


def cells(a,b):
    return tuple(1+i*a+j*b for i,j in DIRECTIONS)


def positive_distinct(a,b):
    return abs(a)+abs(b)<1 and len({Q(1),*cells(a,b)})==9


def rational_root(value):
    assert square_q(value)
    return Q(isqrt(value.numerator),isqrt(value.denominator))


def equations(values, delta, branch):
    scale = lcm(*(rational_root(v).denominator for i in branch for v in (values[i],values[i]+delta[i])))
    c = [int(values[i]*scale**2) for i in branch]
    d = [int(delta[i]*scale**2) for i in branch]
    assert all(c[j]==values[i]*scale**2 and d[j]==delta[i]*scale**2 for j,i in enumerate(branch))
    K = d[0]*d[1]*d[2]
    roots = [K*v//k for v,k in zip(c,d)]
    A = sum(roots)
    B = sum(u*v for u,v in combinations(roots,2))
    P = (Q(0), Q(K*isqrt(c[0])*isqrt(c[1])*isqrt(c[2])))
    R = (Q(K), Q(K*isqrt(c[0]+d[0])*isqrt(c[1]+d[1])*isqrt(c[2]+d[2])))
    assert all(y*y == (x+roots[0])*(x+roots[1])*(x+roots[2]) for x,y in (P,R))
    return A,B,K,P,R


def pencil_catalogue():
    with redirect_stdout(StringIO()):
        recipes = bp.geometry()
    obtained = []
    for (d,e),omit,indices,_ in recipes:
        if e==0:
            continue
        delta = tuple(Q(i*d+j*e,bp.M) for i,j in DIRECTIONS)
        # Use the same integral pencil as the previous task, with seed parameter 0.
        slope = [int(delta[i]*bp.M) for i in indices]
        K = slope[0]*slope[1]*slope[2]
        roots = [K*bp.VALUES[i]//k for i,k in zip(indices,slope)]
        a,b = sum(roots),sum(u*v for u,v in combinations(roots,2))
        P = (Q(0),Q(K)*isqrt(bp.VALUES[indices[0]])*isqrt(bp.VALUES[indices[1]])*isqrt(bp.VALUES[indices[2]]))
        R, D = P,affine_add(P,P,a,b)
        for n in range(3,bp.BOUND+1,2):
            R = affine_add(R,D,a,b)
            t = R[0]/K
            point = (BRE[0]+Q(d,bp.M)*t,BRE[1]+Q(e,bp.M)*t)
            if positive_distinct(*point) and orbit(*point)!=orbit(*BRE):
                assert sum(map(square_q,cells(*point)))==5
                obtained.append(orbit(*point))
    assert len(obtained)==46
    return set(obtained)


def tangent_catalogue():
    with redirect_stdout(StringIO()):
        conics = tc.four_through_bremner()
    recovered = set()
    for D in conics.values():
        forms,seed = tc.parametrize(D,tc.BRE)
        fields = tc.rebase(tc.evaluations(forms),seed)
        tangent = set(tc.tangencies(D))
        residual = [i for i,f in enumerate(fields) if i not in tangent and tc.sqrt_q(f[0]) is not None]
        for i,j in combinations(residual,2):
            if tc.M not in tangent and tc.M not in (i,j):
                continue
            for ii,jj in ((i,j),(j,i)):
                step = tc.quartic_step(fields[ii],fields[jj])
                if step is None:
                    continue
                _,s,t = step
                C = tc.qeval(fields[tc.M],s,t)
                if not C:
                    continue
                point = tuple(Q(tc.qeval(fields[tc.LABELS.index(pair)],s,t)/C-1) for pair in ((1,0),(0,1)))
                if positive_distinct(*point) and orbit(*point)!=orbit(*BRE):
                    assert sum(map(square_q,cells(*point)))==5
                    recovered.add(orbit(*point))
    assert len(recovered)==52
    return recovered


def height(point):
    return max(max(abs(q.numerator),q.denominator) for q in point)


def catalogue():
    pencil,tangent = pencil_catalogue(),tangent_catalogue()
    assert not pencil & tangent
    print(f'CATALOGUES pencil={len(pencil)} tangent={len(tangent)}')
    return [(v,'pencil' if v in pencil else 'tangent') for v in sorted(pencil|tangent,key=lambda z:(height(z),z))]


def on_old_line(P,R):
    a,b = P
    c,d = R[0]-a,R[1]-b
    if (not c and abs(a)==Q(5544,7225)) or (not d and abs(b)==Q(5544,7225)):
        return True
    return any(c*(v-b)==d*(u-a) for u,v in orientations(*BRE))


def recipes(seeds):
    orientations_data = {p:[(q,cells(*q),{i for i,v in enumerate(cells(*q)) if square_q(v)})
                               for q in orientations(*p)] for p,_ in seeds}
    counts, signatures = Counter(), Counter()
    exceptional = []
    pools = {}
    for (p,ps),(q,qs) in combinations(seeds,2):
        pv = cells(*p)
        p_squares = {i for i,v in enumerate(pv) if square_q(v)}
        tag = tuple(sorted((ps,qs)))
        for r,rv,r_squares in orientations_data[q]:
            counts['alignments'] += 1
            common = p_squares & r_squares
            if len(common)<3:
                counts['fewer_than_three_common'] += 1
                continue
            if on_old_line(p,r):
                counts['old_lines'] += 1
                continue
            delta = tuple(y-x for x,y in zip(pv,rv))
            groups = {}
            constants = []
            for i in sorted(common):
                if delta[i]:
                    groups.setdefault(delta[i]/pv[i],[]).append(i)
                else:
                    constants.append(i)
            signatures[(len(common),len(groups),len(constants))] += 1
            if len(common)>=4 and len(groups)<=3:
                exceptional.append((p,r,tag,tuple(groups.values()),tuple(constants)))
            elif len(groups)>=3:
                for trio in combinations(groups.values(),3):
                    forced = sum(map(len,trio))+len(constants)
                    branch = tuple(g[0] for g in trio)
                    order = (-forced,-len(common),max(height(p),height(r)),height(p)+height(r),p,r,branch)
                    pools.setdefault(tag,[]).append((order,p,r,branch,forced,len(common)))
    print(f'CENSUS {dict(counts)} SIGNATURES {dict(sorted(signatures.items()))}')
    print(f'EXCEPTIONAL count={len(exceptional)} branch_counts={dict(Counter(len(e[3]) for e in exceptional))}')
    print('POOL', {tag:len(rows) for tag,rows in pools.items()})
    return exceptional,pools


def neg(p):
    return p[0],-p[1]


def torsion_order(p, double, a, b):
    if double is not None and (9*double[0]+3*a).denominator>1:
        return 0
    R = None
    for n in range(1,9):
        R = affine_add(R,p,a,b)
        if R is None:
            return n
    return 0


def mixed_line(values,delta,branch,counts):
    a,b,K,P,R = equations(values,delta,branch)
    P2,R2 = affine_add(P,P,a,b),affine_add(R,R,a,b)
    for S,D in ((P,P2),(R,R2)):
        counts[f'input_torsion_order_{torsion_order(S,D,a,b)}'] += 1
    if P2 is not None and R2 is not None and (P2==R2 or P2==neg(R2)):
        counts['inputs_equal_mod_two_torsion_and_sign'] += 1
    for name,p,q in (('P+2Q',P,R2),('P-2Q',P,neg(R2) if R2 else None),
                     ('2P+Q',P2,R),('2P-Q',P2,neg(R))):
        point = affine_add(p,q,a,b)
        if point is None:
            counts['identity'] += 1
        elif point[1]==0:
            counts['zero_forced_field'] += 1
        else:
            yield name,point[0]/K,(a,b,K,P,R)


def integer_board(a,b):
    raw = ((1+a,1-a-b,1+b),(1-a+b,Q(1),1+a-b),(1-b,1+a+b,1-a))
    e = lcm(*(rational_root(value).denominator for row in raw for value in row if square_q(value)))
    if any((value*e*e).denominator>1 for row in raw for value in row):
        e = lcm(e,a.denominator,b.denominator)
    grid = tuple(tuple(int(value*e*e) for value in row) for row in raw)
    assert all(value*e*e==entry for row,integers in zip(raw,grid) for value,entry in zip(row,integers))
    lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums==(3*e*e,)*8
    return e,grid,sums


def run_lifts(seeds,exceptional,pools):
    known = {p for p,_ in seeds} | {orbit(*BRE)}
    seen = set()
    counts = Counter()
    if exceptional:
        selected = [(p,q,tuple(g[0] for g in groups),sum(map(len,groups))+len(constants),tag)
                    for p,q,tag,groups,constants in exceptional]
        print('SELECTION exceptional',Counter(len(r[2]) for r in selected))
    else:
        selected = []
        for tag,rows in sorted(pools.items()):
            pairs = set()
            for _,p,q,branch,forced,_ in sorted(rows):
                if (p,q) not in pairs and len(pairs)==PAIR_CAP:
                    continue
                pairs.add((p,q))
                selected.append((p,q,branch,forced,tag))
        print('SELECTION fallback',dict(Counter(r[4] for r in selected)),
              'forced_noncentral',dict(Counter(r[3] for r in selected)),
              'pairs',dict(Counter(tag for p,q,tag in {(p,q,tag) for p,q,_,_,tag in selected})))
    best = None
    for p,q,branch,forced,tag in selected:
        pv,qv = cells(*p),cells(*q)
        delta = tuple(y-x for x,y in zip(pv,qv))
        assert len(branch)==3
        for label,t,model in mixed_line(pv,delta,branch,counts):
            counts['affine_lifts'] += 1
            a,b = (u+t*(v-u) for u,v in zip(p,q))
            if abs(a)+abs(b)>=1:
                counts['nonpositive'] += 1
                continue
            if not positive_distinct(a,b):
                counts['collision'] += 1
                continue
            key = orbit(a,b)
            if key in known:
                counts['known_orbit'] += 1
                continue
            if key in seen:
                counts['duplicate_orbit'] += 1
                continue
            seen.add(key)
            values = cells(a,b)
            assert all(square_q(values[i]) for i in branch)
            score = 1+sum(map(square_q,values))
            assert score>=forced+1
            counts[score] += 1
            ranking = (score,-height((a,b)))
            if best is None or ranking>best[0]:
                best = (ranking,p,q,branch,forced,tag,label,t,a,b,model)
            if score>=7:
                print('IMPROVEMENT',score,(p,q,branch,label,t,a,b),integer_board(a,b),flush=True)
            if score==9:
                print('WITNESS',integer_board(a,b),flush=True)
                raise SystemExit(0)
    print('RESULT',dict(counts))
    print('BEST',best)
    if best is not None:
        print('BOARD',integer_board(best[8],best[9]))


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    seeds = catalogue()
    exceptional,pools = recipes(seeds)
    if sys.argv[1:] == ['lift']:
        run_lifts(seeds,exceptional,pools)
