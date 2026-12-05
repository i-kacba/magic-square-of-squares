"""A common odd interior corner with independent last two rows."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt

from sympy import isprime

from WitnessCubedTwoFree import form, power, reconstruct, words
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquared import coeffs, MODULI
from WitnessFourPrimeCubedOdd import fourth_residues, hensel, rb
from WitnessQuarticOddInteriorSearch import completions

ORDER = (0,1,2,3)
ROWS = ((3,0,0,4),(3,0,0,0),(1,1,-1,1),(1,1,1,1))
SIGNS = (1,1,1,1)
QGENS = ((4,1),(9,4),(8,7),(12,7))


def recover(P,Q,rows,signs,stats):
    p,q = rb.norm(P),rb.norm(Q)
    co = coeffs(P,Q,rows)
    mask = rows[2]
    quad = form(co,mask,signs)
    dirs = rb.rational_directions(*quad)
    if dirs is None:
        stats['identity in first orientation'] += 1
        co,mask,signs = switched(co,mask,signs)
        quad = form(co,mask,signs)
        dirs = rb.rational_directions(*quad)
    assert dirs is not None, (P,Q,rows)
    if dirs:
        stats['rational fibres'] += 1
        stats['rational directions'] += len(dirs)
        if stats['rational fibres']<=8:
            print('DIRECTIONS',P,Q,quad,dirs,flush=True)
    for direction in dirs:
        for z,r,w,s in completions(co,mask,signs,direction,stats):
            grid,roots = reconstruct(co,mask,signs,z,w,p*p*q*q*r*s)
            print('GRID',P,Q,(p,q,r,s),z,w,grid,roots,flush=True)
            if min(grid)>0 and len(set(grid))==9:
                print('FULL',P,Q,rows,signs,grid,flush=True)
                raise SystemExit(90)
            stats['degenerate grids'] += 1
            yield z,w,grid,roots


def control():
    A = (2,1)
    P = power(A,3)
    Q = rb.star(A)
    R = power(Q,6)
    S = power(A,4)
    stats = Counter()
    got = list(recover(P,Q,ROWS,(1,1,-1,1),stats))
    assert any(z==rb.fourth(R) and w==rb.fourth(S) and min(grid)>0
               and len(set(grid))==3 for z,w,grid,_ in got)
    print('CONTROL',ROWS,(1,1,-1,1),'rank',rank_det(ROWS),dict(stats),flush=True)


def generator_root(Q,k):
    q = rb.norm(Q)
    t = -Q[0]*pow(Q[1],-1,q)%q
    return hensel(q,t,lambda i:i*i+1,lambda i:2*i,k)


def q_parameters(Q):
    q = rb.norm(Q)
    assert isprime(q) and q%16==1
    i = generator_root(Q,3)
    roots = [hensel(q,z,lambda t:t**8+1,lambda t:8*t**7,2)
             for z in range(1,q) if (pow(z,8,q)+1)%q==0]
    slopes = sorted({(t-1)*pow(i*(t+1),-1,q*q)%(q*q) for t in roots})
    assert len(slopes)==8
    print('Q CHART',Q,q,'i mod q^3',i,'slopes mod q^2',slopes,flush=True)
    return q,i,slopes


def generators(q,slopes,upper):
    modulus = q*q
    for x in range(2,upper+1):
        if x%q==0:
            continue
        residues = {x*t%modulus for t in slopes}
        for z in sorted(residues):
            first = (z+x-1)%modulus-x+1
            for y in range(first,x,modulus):
                if y==0 or gcd(x,y)!=1 or (x+y)%2==0:
                    continue
                p = x*x+y*y
                if p!=q and isprime(p):
                    yield (x,y),p


def q_leading(P,Q,q,i):
    x,y = P
    m = q**3
    M = (x+i*y)*pow(x-i*y,-1,m)%m
    v,rem = divmod(pow(M,8,m)+1,q*q)
    assert rem==0
    k = pow(Q[0]-i*Q[1],-4,q)*pow(M,2,q)%q
    return v%q,k


def verify_q_residue(P,Q,q,i,tau,k):
    m = q**3
    x,y = P
    M = (x+i*y)*pow(x-i*y,-1,m)%m
    V = -k*pow(tau,-1,q)%q
    U = (1+q*q*k*pow(V,-1,q))%m
    a,b,c,d = (-q*q*k)%m,U*V%m,V,pow(M,8,m)*U*V%m
    assert (c-a-b)%m==0 and (d-a+b)%m==0
    return V,(a,b,c,d)


def p_residue(P,Q,p):
    m = p*p
    i = generator_root(P,2)
    L = (Q[0]+i*Q[1])*pow(Q[0]-i*Q[1],-1,m)%m
    return i,pow(L,8,m)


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
        vs = words(co,ROWS[2],(1,y))
        f,_ = rb.signed_errors(vs,ORDER,SIGNS)
        vs = tuple(rb.mul(rb.star(f),v) for v in vs)
        re,im = zip(*vs)
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k==A*m and C*l==B*m:
            return False
    return True


def experiment(upper):
    control()
    print('PROFILE',ROWS,SIGNS,'rank',rank_det(ROWS),flush=True)
    tables = {m:fourth_residues(m) for m in MODULI}
    fixture = False
    for Q0 in QGENS:
        for Q in (Q0,rb.star(Q0)):
            q,i,slopes = q_parameters(Q)
            stats = Counter()
            for P,p in generators(q,slopes,upper):
                stats['prime P with q^2 condition'] += 1
                re = power(P,8)[0]
                assert p*p>q and re and re%(q*q)==0
                tau,k = q_leading(P,Q,q,i)
                if not tau or pow((-k*pow(tau,-1,q))%q,(q-1)//4,q)!=1:
                    continue
                stats['q^3 unit fourth conditions'] += 1
                v,rs = verify_q_residue(P,Q,q,i,tau,k)
                if not fixture:
                    co = coeffs(P,Q,ROWS)
                    mods = {}
                    for m,table in tables.items():
                        if m in (p,q):
                            continue
                        sol = modular_directions(co,m,table)
                        if sol is None:
                            stats['first local rejection '+str(m)] += 1
                            break
                        mods[m] = sol
                    else:
                        if real_noncolliding(co):
                            A,B,C = form(co,ROWS[2],SIGNS)
                            delta = B*B-4*A*C
                            certs = tuple(l for l in range(3,252,4)
                                          if isprime(l) and pow(delta%l,(l-1)//2,l)==l-1)
                            fixture = True
                            print('LIVE',P,Q,(p,q),'p targets',p_residue(P,Q,p),
                                  'q^3',(tau,k,v,rs),'fourth directions',mods,
                                  'certificate primes',certs,'quad',(A,B,C),flush=True)
                list(recover(P,Q,ROWS,SIGNS,stats))
            print('RESULT',Q,q,'x range',(2,upper),dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]))

