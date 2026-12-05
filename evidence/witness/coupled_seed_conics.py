"""Two common opposite pairs and two simultaneously prescribed new roots."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm
import sys

from sympy import Matrix, Poly, symbols

import double_seed as ds
from center_first import square_q


DIR = ((1,0),(0,1),(1,1),(1,-1))
T = symbols('t')
LIMIT = 8
CORRECTIONS = (Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2))
PARAMETER_HEIGHT = 192
SIEVE_PRIMES = (5,7,11,13,17,19,23,29,31,37,41,43,47)


def offset(point,direction):
    a,b = point
    i,j = DIR[direction]
    return i*a+j*b


def square_mask(point):
    return tuple(tuple(s for s in (-1,1) if square_q(1+s*offset(point,j))) for j in range(4))


def recipes():
    seeds = [(ds.orbit(*ds.BRE),'Bremner'),*ds.catalogue()]
    masks = {r:square_mask(r) for p,_ in seeds for r in ds.orientations(*p)}
    pools = {True:[],False:[]}
    counts = Counter()
    for (p,source),(r,src2) in combinations(seeds,2):
        P = masks[p]
        for q in ds.orientations(*r):
            S = masks[q]
            cover = tuple(i for i in range(4) if len(P[i])==len(S[i])==2)
            if len(cover)!=2:
                continue
            counts['two_common_pairs'] += 1
            i,j = tuple(i for i in range(4) if i not in cover)
            for f,g in ((i,j),(j,i)):
                for sf,sg in product(P[f],S[g]):
                    crossed = (sf not in S[f]) + (sg not in P[g])
                    record = p,q,source,src2,cover,(f,sf),(g,sg)
                    key = -crossed,max(ds.height(p),ds.height(q)),ds.height(p)+ds.height(q),record
                    pools[source=='Bremner'].append((key,record))
                    counts['opposed_anchor_choices'] += 1
    print('CENSUS',dict(counts),'pools',{k:len(v) for k,v in pools.items()},flush=True)
    selected = [rec for tag in (True,False) for _,rec in sorted(pools[tag])[:LIMIT]]
    return seeds,selected


def circle_parameter(d):
    r,s = ds.rational_root(1+d),ds.rational_root(1-d)
    x,y = (r+s)/2,(r-s)/2
    u = y/(1+x)
    assert 4*u*(1-u*u)/(1+u*u)**2==d
    return u


def poly(expr):
    return Poly(expr,T,domain='QQ')


def cover_polys(p,q,cover,reverse):
    # Parametrize each complete pair by a secant on its root conic.
    # In the second chart exchange the two half-roots at the second endpoint.
    pieces = []
    for pos,index in enumerate(cover):
        u,v = circle_parameter(offset(p,index)),circle_parameter(offset(q,index))
        if reverse is True or reverse == ('first' if pos==0 else 'second'):
            v = (1-v)/(1+v)
        U = poly(u+(v-u)*T)
        den = lcm(u.denominator,v.denominator)
        N = den*U
        pieces.append((4*N*den*(den*den-N*N),(den*den+N*N)**2,U))
    (u,us,U),(v,vs,V) = pieces
    i,j = DIR[cover[0]]
    k,l = DIR[cover[1]]
    det = i*l-j*k
    a = det*(l*u*vs-j*v*us)
    b = det*(i*v*us-k*u*vs)
    M = det*det*us*vs
    assert (Q(a.eval(0)/M.eval(0)),Q(b.eval(0)/M.eval(0)))==p
    assert (Q(a.eval(1)/M.eval(1)),Q(b.eval(1)/M.eval(1)))==q
    return M,a,b,U,V


def face(M,a,b,target):
    j,s = target
    i,j = DIR[j]
    return M+s*(i*a+j*b)


def root_jet(F,x,r):
    # The normalized polynomial has F(x)=1. Expand its positive root.
    assert F.eval(x)==1
    coefficients = [Q(1)]
    derivative = F
    factorial = 1
    for j in range(1,r):
        derivative = derivative.diff()
        factorial *= j
        prior = sum(coefficients[k]*coefficients[j-k] for k in range(1,j))
        coefficients.append((Q(derivative.eval(x))/factorial-prior)/2)
    return poly(sum(c*(T-x)**k for k,c in enumerate(coefficients)))


def simultaneous(F,G,order,slope):
    a,b = poly(T**order),poly(slope*(T-1)**order)
    h,u = root_jet(F,0,order),root_jet(G,1,order)
    R = b*h-a*u
    C = R*R+b*b*F-a*a*G
    resultant = C*C-4*R*R*b*b*F
    # At the two seeds the resultant vanishes due to the matched local roots.
    if resultant.is_zero:
        return None,(a,b,R,C)
    for factor in (poly(T),poly(T-1)):
        while resultant.rem(factor).is_zero:
            resultant = resultant.exquo(factor)
    return resultant,(a,b,R,C)


def rational_parameters(E):
    _,raw = E.clear_denoms(convert=True)
    _,primitive = raw.primitive()
    cs = tuple(map(int,primitive.all_coeffs()))
    for p in (2,3,*SIEVE_PRIMES):
        coeffs = tuple(c%p for c in cs)
        if coeffs[0] and all(homogeneous(tuple(reversed(coeffs)),t,1)%p
                             for t in range(p)):
            # The leading coefficient rules out the projective class at infinity.
            return {},(p,coeffs)
    return primitive.ground_roots(),None


def square_root(q):
    return ds.rational_root(q) if square_q(q) else None


def ranks_as_conic(data):
    M,a,b,_,_ = data
    return Matrix([[u.nth(i) for i in range(17)] for u in
                   (M*M,M*a,M*b,a*a,a*b,b*b)]).rank()


def homogeneous(coeffs,n,d):
    v,scale = coeffs[-1],d
    for c in reversed(coeffs[:-1]):
        v = n*v+c*scale
        scale *= d
    return v


def integral_coeffs(F):
    coeffs = tuple(Q(F.nth(i)) for i in range(9))
    assert all(c.denominator==1 for c in coeffs)
    return tuple(int(c) for c in coeffs)


def is_square_int(n):
    return n>=0 and isqrt(n)**2==n


def sieve_fields(F,G):
    fs = list(map(integral_coeffs,(F,G)))
    tables = {}
    for p in SIEVE_PRIMES:
        squares = {i*i%p for i in range(p)}
        tables[p] = tuple(tuple(sum((1<<i) for i,f in enumerate(fs)
                                    if homogeneous(f,n,d)%p in squares)
                                for d in range(p)) for n in range(p))
    return fs,tables


def primitive_residue_test(forms,p,exponent):
    modulus = p**exponent
    squares = {i*i%modulus for i in range(modulus)}
    cleaned = []
    for form in forms:
        c = integral_coeffs(form)
        assert any(c)
        while all(v%(p*p)==0 for v in c):
            c = tuple(v//(p*p) for v in c)
        cleaned.append(tuple(v%modulus for v in c))
    kept = [0,0]
    denominator = [modulus,modulus]
    for n,d in product(range(modulus),repeat=2):
        if n%p==d%p==0:
            continue
        if all(homogeneous(c,n,d)%modulus in squares for c in cleaned[:2]):
            kept[0] += 1
            denominator[0] = gcd(denominator[0],d)
            if all(homogeneous(c,n,d)%modulus in squares for c in cleaned[2:]):
                kept[1] += 1
                denominator[1] = gcd(denominator[1],d)
    return kept,denominator


def local_tests(selected):
    counts = Counter()
    moduli = ((2,5),(3,3),(5,2),*((p,1) for p in SIEVE_PRIMES if p!=5))
    for idx,(p,q,_,_,cover,f,g) in enumerate(selected):
        for reverse in (False,True):
            data = cover_polys(p,q,cover,reverse)
            if ranks_as_conic(data)<6:
                continue
            M,a,b,_,_ = data
            F,G = face(M,a,b,f),face(M,a,b,g)
            forms = F,G,face(M,a,b,(f[0],-f[1])),face(M,a,b,(g[0],-g[1]))
            bounds = [1,1]
            for prime,depth in moduli:
                kept,den = primitive_residue_test(forms,prime,depth)
                for j in (0,1):
                    if not kept[j]:
                        counts[f'local_empty_{2+2*j}'] += 1
                        bounds[j] = 0
                    else:
                        bounds[j] *= den[j]
                if den!=[1,1]:
                    print('LOCAL',idx,reverse,prime**depth,kept,den,flush=True)
            for j in (0,1):
                counts[f'height_excluded_{2+2*j}'] += bounds[j]==0 or bounds[j]>PARAMETER_HEIGHT
            print('LOCAL_BOUNDS',idx,reverse,bounds,flush=True)
    print('LOCAL_TOTAL',dict(counts),flush=True)


def emit(score,x,y,idx,reverse,label,t):
    e,board,sums = ds.integer_board(x,y)
    print('BOARD',score,idx,reverse,label,t,e,board,sums,flush=True)
    if score==9:
        print('WITNESS',board,sums,flush=True)
        raise SystemExit(10)


def sieve(data,F,G,idx,reverse,counts,known,seen):
    fs,tables = sieve_fields(F,G)
    for d in range(1,PARAMETER_HEIGHT+1):
        for n in range(-PARAMETER_HEIGHT,PARAMETER_HEIGHT+1):
            if gcd(n,d)!=1 or n in (0,d):
                continue
            counts['sieve_projective_parameters'] += 1
            mask = 3
            for p,table in tables.items():
                mask &= table[n%p][d%p]
                if not mask:
                    break
            if not mask:
                continue
            counts['sieve_exact_parameters'] += 1
            hits = tuple(bool(mask&(1<<i)) and is_square_int(homogeneous(f,n,d))
                         for i,f in enumerate(fs))
            if any(hits):
                counts['sieve_joint' if all(hits) else 'sieve_one'] += 1
                t = Q(n,d)
                check = check_parameter(data,t,counts,known,seen)
                if check:
                    emit(*check,idx,reverse,('sieve',hits),t)


def check_parameter(data,t,counts,known,seen):
    M,a,b,U,V = data
    m = M.eval(t)
    assert m>0
    x,y = Q(a.eval(t)/m),Q(b.eval(t)/m)
    values = (Q(1),*ds.cells(x,y))
    roots = tuple(map(square_root,values))
    score = sum(r is not None for r in roots)
    counts[f'cells_{score}'] += 1
    lines = (1+x+1-x-y+1+y,1-x+y+1+1+x-y,1-y+1+x+y+1-x,
             1+x+1-x+y+1-y,1-x-y+1+1+x+y,1+y+1+x-y+1-x,
             1+x+1+1-x,1+y+1+1-y)
    assert lines==(3,)*8
    if not ds.positive_distinct(x,y):
        counts['nonpositive_or_collision'] += 1
        positive = min(values)>0
        distinct = len(set(values))==9
        if score>=7:
            print('REJECT',score,t,'positive',positive,'distinct',distinct,
                  'offsets',(x,y),flush=True)
        return None
    key = ds.orbit(x,y)
    if key in known or key in seen:
        counts['known_or_repeat'] += 1
        return None
    seen.add(key)
    counts[f'new_{score}'] += 1
    return score,x,y


def scan(seeds,selected,lo,hi,charts=(False,True),eliminate=True):
    counts = Counter()
    known = {p for p,_ in seeds}
    seen = set()
    for idx,record in enumerate(selected[lo:hi],lo):
        p,q,src1,src2,cover,f,g = record
        print('RECIPE',idx,record,flush=True)
        for reverse in charts:
            data = cover_polys(p,q,cover,reverse)
            rank = ranks_as_conic(data)
            counts[f'plane_rank_{rank}'] += 1
            if rank<6:
                continue
            M,a,b,_,_ = data
            F,G = face(M,a,b,f),face(M,a,b,g)
            assert square_q(Q(F.eval(0))) and square_q(Q(G.eval(1)))
            raw_F,raw_G = F,G
            F,G = F.mul_ground(1/F.eval(0)),G.mul_ground(1/G.eval(1))
            for order,slope in product((1,2),CORRECTIONS if eliminate else ()):
                counts['resultants'] += 1
                E,forms = simultaneous(F,G,order,slope)
                if E is None:
                    counts['identically_zero'] += 1
                    continue
                counts[f'degree_{E.degree()}'] += 1
                answers,obstruction = rational_parameters(E)
                if obstruction is not None:
                    counts['eliminant_modular_exclusion'] += 1
                    if counts['eliminant_modular_exclusion']==1:
                        print('ELIMINANT_CONTROL',idx,reverse,order,slope,obstruction,flush=True)
                for answer in answers:
                    t = Q(answer)
                    assert t not in (0,1)
                    A,B,R,C = (Q(h.eval(t)) for h in forms)
                    if R:
                        u = C/(2*R*B)
                        v = (B*u-R)/A
                        assert u*u==F.eval(t) and v*v==G.eval(t)
                    else:
                        counts['zero_eliminant_middle'] += 1
                        assert B*B*F.eval(t)==A*A*G.eval(t)
                        if square_root(Q(F.eval(t))) is None:
                            counts['failed_zero_middle_lift'] += 1
                            continue
                        assert square_q(Q(G.eval(t)))
                    counts['rational_joint_lifts'] += 1
                    check = check_parameter(data,t,counts,known,seen)
                    if check is not None:
                        emit(*check,idx,reverse,('elimination',order,slope),t)
            sieve(data,raw_F,raw_G,idx,reverse,counts,known,seen)
    print('TOTAL',lo,hi,dict(counts),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    seeds,selected = recipes()
    if sys.argv[1:] == ['plan']:
        for j,r in enumerate(selected):
            print('PLAN',j,r,flush=True)
    elif sys.argv[1:] == ['local']:
        local_tests(selected)
    elif sys.argv[1:] == ['inspect']:
        scan(seeds,selected,0,4,eliminate=False)
    elif sys.argv[1:] == ['mixed']:
        scan(seeds,selected,0,2,charts=('first','second'))
    else:
        lo,hi = map(int,sys.argv[1:3])
        scan(seeds,selected,lo,hi)
