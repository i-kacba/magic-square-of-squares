"""Two distinct odd interior corners at depth two with two unrestricted blocks."""
from collections import Counter
from itertools import combinations
from math import isqrt

from sympy import isprime

from WitnessCubedTwoFree import form, reconstruct, words
from WitnessFourPrimeOddInterior import p_parts, rank_det, switched
from WitnessFourPrimeCubedOdd import fourth_residues, hensel, rb
from WitnessQuarticOddInteriorSearch import completions, split_generators

ORDER = (0,1,2,3)
ROWS = ((3,0,0,4),(0,3,4,4),(1,-1,1,-1),(1,1,1,1))
SIGNS = (1,-1,-1,-1)
PGENS = ((6,1),(7,2),(8,3),(10,1),(11,4),(13,2))
MODULI = (256,3,5,7,11,13,17,19,23,29,31)


def coeffs(P,Q,rows):
    pp, qq = p_parts(P),p_parts(Q)
    return tuple(rb.mul(pp[i-2],qq[j-2]) for i,j in zip(*rows[:2]))


def recover(P,Q,rows,signs,stats):
    p,q = rb.norm(P),rb.norm(Q)
    co = coeffs(P,Q,rows)
    mask = rows[2]
    quad = form(co,mask,signs)
    directions = rb.rational_directions(*quad)
    if directions is None:
        stats['identity in first orientation'] += 1
        co,mask,signs = switched(co,mask,signs)
        quad = form(co,mask,signs)
        directions = rb.rational_directions(*quad)
    assert directions is not None, (P,Q,rows)
    if directions:
        stats['rational fibres'] += 1
        stats['rational directions'] += len(directions)
        if stats['rational fibres']<=8:
            print('DIRECTIONS',P,Q,quad,directions,flush=True)
    for direction in directions:
        for z,r,w,s in completions(co,mask,signs,direction,stats):
            grid,roots = reconstruct(co,mask,signs,z,w,p*p*q*q*r*s)
            print('GRID',P,Q,(p,q,r,s),z,w,grid,roots,flush=True)
            if min(grid)>0 and len(set(grid))==9:
                print('FULL',P,Q,rows,signs,grid,flush=True)
                raise SystemExit(90)
            stats['degenerate grids'] += 1
            yield z,w,grid,roots


def control():
    rows = ((3,0,4,4),(0,3,0,0),(1,-1,1,-1),(1,1,1,1))
    signs = (1,1,1,1)
    assert rank_det(rows)
    A = (2,1)
    B = rb.sq(A)
    stats = Counter()
    got = list(recover(A,B,rows,signs,stats))
    assert any(z==rb.fourth(A) and w==rb.fourth(B) and min(grid)>0
               and len(set(grid))==3 for z,w,grid,_ in got)
    print('CONTROL',rows,signs,'rank determinant',rank_det(rows),dict(stats),flush=True)


def root_own(P):
    p = rb.norm(P)
    j = -P[0]*pow(P[1],-1,p)%p
    return hensel(p,j,lambda t:t*t+1,lambda t:2*t,2)


def opposite_ratio(A,p,i):
    a,b = A
    return (a+i*b)*pow(a-i*b,-1,p*p)%(p*p)


def local_centres(P,Q):
    p,q = rb.norm(P),rb.norm(Q)
    ip,iq = root_own(P),root_own(Q)
    L,M = opposite_ratio(Q,p,ip),opposite_ratio(P,q,iq)
    U,V = pow(L,-2,p*p),pow(L,-8,p*p)
    A,B = pow(M,8,q*q),pow(M,-6,q*q)
    if pow(U,(p-1)//4,p)!=1 or pow(B,(q-1)//4,q)!=1:
        return None
    assert pow(V,(p-1)//4,p)==1 and pow(A,(q-1)//4,q)==1
    return (p,ip,U,V),(q,iq,A,B)


def verify_centre_residue(P,Q,loc,at_p):
    p,i,U,V = loc
    m = p*p
    a = ROWS[0 if at_p else 1]
    b = ROWS[1 if at_p else 0]
    other = Q if at_p else P
    off = []
    for j,k,h,e in zip(a,b,ROWS[2],SIGNS):
        if j in (1,3):
            off.append(0)
            continue
        sign = 1 if j==0 else -1
        plus,minus = (other[0]+sign*i*other[1])%m,(other[0]-sign*i*other[1])%m
        c = pow(plus,2*k,m)*pow(minus,8-2*k,m)
        off.append(e*sign*c*(U if h==sign else 1)*(V if sign==1 else 1)%m)
    a,b,c,d = off
    assert (c-a-b)%m==0 and (d-a+b)%m==0
    return tuple(off)


def modular_directions(co,m,directions):
    co = tuple((x%m,y%m) for x,y in co)
    for z in directions:
        f,h = rb.signed_errors(words(co,ROWS[2],z),ORDER,SIGNS)
        if rb.area(f,h)%m:
            continue
        for w in directions:
            if rb.mul(w,f)[1]%m==0 and rb.mul(w,h)[1]%m==0:
                return z,w
    return None


def real_noncolliding(co):
    A,B,C = form(co,ROWS[2],SIGNS)
    d = B*B-4*A*C
    if not C or d<=0 or isqrt(d)**2==d:
        return False

    def tests(y):
        vs = tuple(rb.scale(z,s) for z,s in zip(words(co,ROWS[2],(1,y)),SIGNS))
        f,_ = rb.signed_errors(vs,ORDER,(1,1,1,1))
        vs = tuple(rb.mul(rb.star(f),v) for v in vs)
        re,im = zip(*vs)
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k==A*m and C*l==B*m:
            return False
    return True


def experiment(limit):
    control()
    print('PROFILE',ROWS,SIGNS,'rank determinant',rank_det(ROWS),flush=True)
    table = {m:fourth_residues(m) for m in MODULI}
    stats = Counter()
    fixtures = []
    for P0 in PGENS:
        assert isprime(rb.norm(P0))
        for P in (P0,rb.star(P0)):
            p = rb.norm(P)
            for Q,q in split_generators(limit):
                if p==q:
                    continue
                stats['fixed generator pairs'] += 1
                loc = local_centres(P,Q)
                if loc is None:
                    continue
                stats['both interior primes'] += 1
                residues = tuple(verify_centre_residue(P,Q,L,t) for L,t in zip(loc,(True,False)))
                co = coeffs(P,Q,ROWS)
                for m in MODULI:
                    if modular_directions(co,m,table[m]) is None:
                        stats['first obstruction at '+str(m)] += 1
                        break
                else:
                    stats['all local tests'] += 1
                    if real_noncolliding(co):
                        stats['real noncolliding'] += 1
                        if len(fixtures)<4:
                            quad = form(co,ROWS[2],SIGNS)
                            delta = quad[1]**2-4*quad[0]*quad[2]
                            mods = tuple(l for l in range(3,252,4)
                                         if isprime(l) and pow(delta%l,(l-1)//2,l)==l-1)
                            fixture = P,Q,(p,q),loc,residues,mods
                            fixtures.append(fixture)
                            print('LIVE',fixture,'quad',quad,flush=True)
                list(recover(P,Q,ROWS,SIGNS,stats))
    print('RESULT','x range',(2,limit),'P generators',PGENS,dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]))

