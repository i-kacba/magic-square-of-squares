from fractions import Fraction as Q
from math import gcd,isqrt


def root(x):
    x = Q(x)
    if x < 0:
        return None
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    return Q(a,b) if a*a == x.numerator and b*b == x.denominator else None


def add(p,q,z):
    if p is None: return q
    if q is None: return p
    x,y = p
    t,w = q
    a = -(1+z*z)
    if x==t:
        if y==-w: return None
        slope = (3*x*x+2*a*x+z*z)/(2*y)
    else:
        slope = (w-y)/(t-x)
    X = slope*slope-a-x-t
    return X,-y-slope*(X-x)


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n%p == 0:
            yield p
            while n%p == 0: n//=p
        p += 1
    if n>1: yield n


def seed():
    # Prescribed small catalog for choosing one fixed elliptic quotient.
    catalog = []
    for r in range(2,9):
        for s in range(1,r):
            norm = r*r+s*s
            if norm<=65 and (r+s)%2 and gcd(r,s)==1:
                catalog.append((norm,r,s))
    for _,r,s in sorted(catalog):
        param = Q(s,r)
        z = 4*param*(1-param*param)/(1+param*param)**2
        if z in (Q(24,25),Q(240,289)):
            continue
        a,h = z.numerator,z.denominator
        assert root(h) is not None and Q(0)<z<Q(1)
        candidates = [1]
        for p in prime_factors(a*h):
            candidates += [p*d for d in candidates]
        for b in (1,2):
            for d in sorted(candidates):
                for t in range(1,isqrt(2*(h*b)**2//d)+1):
                    X=d*t*t
                    if gcd(X,b)!=1: continue
                    cube=X*(X-(h*b)**2)*(X-(a*b)**2)
                    if cube<=0: continue
                    Y=isqrt(cube)
                    if Y*Y != cube: continue
                    p=(Q(X,(h*b)**2),Q(Y,(h*b)**3))
                    doubled = add(p,p,z)
                    if doubled is None: continue
                    # A nonintegral abscissa on the integral short model excludes torsion.
                    x_short = 9*h*h*doubled[0]-3*(h*h+a*a)
                    if x_short.denominator>1:
                        print(f'SEED parameter={param} z={z} ints={(X,Y,b)} rational={p} double_short_x={x_short}',flush=True)
                        return z,p
        print(f'NO_SEED parameter={param} z={z} 0<x<=2 denominators=1,2 squareclasses={len(candidates)}',flush=True)
    raise SystemExit('No nontorsion seed in the prescribed catalog')


def run():
    z,seed_point=seed()
    w=root(1-z*z)
    assert w and root(1-z) and root(1+z)
    point=None
    for n in range(1,5):
        point=add(point,seed_point,z)
        X,Y=point
        assert Y*Y == X*(X-1)*(X-z*z)
        D=X*X-2*z*z*X+z*z
        N=X*X-2*X+z*z
        x,y=abs(N/D),abs(2*w*Y/D)
        u,v=x*z,y*w
        assert x*x+y*y==1 and 0<u<z and 0<v and u+v<=1
        assert D+z*N == (1+z)*(X-z)**2 and D-z*N == (1-z)*(X+z)**2
        tests=tuple(root(q) for q in (1-u,1+u,1-v,1+v))
        assert bool(root(D)) == bool(tests[0] and tests[1])
        H,K=x.denominator,z.denominator
        assert (y*H).denominator == (w*K).denominator == 1
        first=(x.numerator,int(y*H),H)
        second=(z.numerator,int(w*K),K)
        if first==(161,240,289) or second==(240,161,289):
            print(f'RESERVED n={n}',flush=True)
            continue
        square_hyp = root(H) is not None and root(K) is not None
        opposite = (first[1]%2==0 and second[0]%2==0)
        distinct = u+v<1 and u not in (v,2*v,v/2)
        common_ok = all(p%8 == 1 for p in prime_factors(gcd(H,K)))
        print(f'POINT n={n} X={X} Y={Y} first={first} second={second} u={u} v={v} '
              f'D_square={bool(root(D))} square_hyp={square_hyp} parity={opposite} nondegenerate={distinct} '
              f'common_prime_ok={common_ok} corners={tuple(bool(r) for r in tests)}',flush=True)
        if square_hyp and opposite and distinct and common_ok and all(tests):
            e=isqrt(H)*isqrt(K)
            C=e*e
            A,B=int(C*u),int(C*v)
            grid=((C+A,C-A-B,C+B),(C+B-A,C,C+A-B),(C-B,C+A+B,C-A))
            roots=tuple(tuple(root(q) for q in row) for row in grid)
            lines=list(grid)+list(zip(*grid))
            lines += [[grid[i][i] for i in range(3)],[grid[i][2-i] for i in range(3)]]
            assert all(q>0 and r is not None for line,labels in zip(grid,roots) for q,r in zip(line,labels))
            assert len({q for line in grid for q in line})==9
            assert all(sum(line)==3*C for line in lines)
            print(f'WITNESS e={e} grid={grid} roots={roots} sum={3*C}',flush=True)


if __name__ == '__main__':
    run()
