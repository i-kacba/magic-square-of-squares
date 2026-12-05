
"""Projective recovery for the squarefree 1:1:2:2 block pattern."""
from collections import Counter
from itertools import permutations, product
from math import gcd, isqrt

PATTERN=((2,2,2,2),(2,2,0,0),(0,1,2,0),(1,0,0,2))
LAYOUTS=tuple((p,(1,*s)) for p in permutations(range(4)) for s in product((1,-1),repeat=3))
LINES=((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
OLD_SUPPORT=(5,13,17,29,1000033,1000037)


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def scale(a,k):
    return a[0]*k,a[1]*k


def star(a):
    return a[0],-a[1]


def sq(a):
    return mul(a,a)


def fourth(a):
    return sq(sq(a))


def norm(z):
    return z[0]**2+z[1]**2


def factors(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            n//=d
            if n%d==0:
                return None
            out.append(d)
        d=(3 if d==2 else d+2)
    if n>1:
        out.append(n)
    return tuple(out)


def block_box(lo,hi,starred):
    for x in range(lo,hi+1):
        for y in range(1,x):
            if (x+y)%2==0 or gcd(x,y)!=1:
                continue
            z=(x,y)
            support=factors(norm(z))
            if support is None:
                continue
            if starred and (len(support)<2 or all(p in OLD_SUPPORT for p in support)):
                continue
            yield z


def directions(z):
    d=gcd(*z)
    assert d
    a,b=(z[0]//d,z[1]//d)
    return (-a,-b) if a<0 or (a==0 and b<0) else (a,b)


def coefficients(a,b):
    A,B=fourth(a),fourth(b)
    D=mul(A,B)
    # Conjugate the whole column when its final digit is 0.
    return (D,star(D),scale(A,norm(b)**2),scale(star(B),norm(a)**2))


def signed_errors(C,p,s):
    a,b,c,d=(scale(C[i],k) for i,k in zip(p,s))
    return (c[0]-a[0]-b[0],c[1]-a[1]-b[1]),(d[0]-a[0]+b[0],d[1]-a[1]+b[1])


def area(a,b):
    return a[0]*b[1]-a[1]*b[0]


def turn_coefficients(C):
    a,b,c,d=C
    return ((-a[1],a[0]),(-b[1],b[0]),(c[1],-c[0]),(d[1],-d[0]))


def quadratic(u,v,p,s):
    f,g=signed_errors(u,p,s)
    h,k=signed_errors(v,p,s)
    return area(f,g),area(f,k)+area(h,g),area(h,k)


def integer_root(n):
    if n<0:
        return None
    r=isqrt(n)
    return r if r*r==n else None


def rational_directions(a,b,c):
    if a:
        d=integer_root(b*b-4*a*c)
        if d is None:
            return ()
        return tuple(sorted({directions((-b+s*d,2*a)) for s in (-1,1)}))
    if b:
        return ((1,0),directions((-c,b)))
    if c:
        return ((1,0),)
    return None


def gaussian_roots(z,n):
    x,y=z
    a,b=integer_root((n+x)//2),integer_root((n-x)//2)
    if (n+x)%2 or a is None or b is None:
        return ()
    return tuple(sorted({(s*a,t*b) for s,t in product((1,-1),repeat=2) if 2*s*t*a*b==y}))


def fourth_roots(D,stats,prefix):
    n=integer_root(isqrt(norm(D)))
    if n is None or n**4!=norm(D):
        stats[prefix+" norm not fourth"]+=1
        return ()
    if n==1:
        stats[prefix+" trivial norm"]+=1
        return ()
    if n%2==0:
        stats[prefix+" even norm"]+=1
        return ()
    roots=set()
    for Z in (D,scale(D,-1)):
        for V in gaussian_roots(Z,n*n):
            for A in gaussian_roots(V,n):
                assert fourth(A)==Z and norm(A)==n
                if gcd(*A)==1:
                    # Use fourth powers as keys, removing only the Gaussian unit.
                    roots.add((Z,n))
    if not roots:
        stats[prefix+" fails Gaussian fourth root"]+=1
    return tuple(sorted(roots))


def stripped(C,Z):
    return tuple(mul(c,Z if i<2 else star(Z)) for i,c in enumerate(C))


def checker(m,n,r,s,C,Z,W,p,sign):
    words=stripped(C,Z)
    v=tuple(k*mul(words[i],W)[1] for i,k in zip(p,sign))
    a,b,c,d=v
    assert a+b==c and a-b==d
    e=m*n*r*s
    E=e*e
    g=(E+a,E-a-b,E+b,E-a+b,E,E+a-b,E-b,E+a+b,E-a)
    assert all(integer_root(x) is not None for x in g)
    assert all(sum(g[i] for i in line)==3*E for line in LINES)
    if min(g)>0 and len(set(g))==9:
        print("FULL","centre root",e,"words",v,"grid",g,flush=True)
        raise SystemExit(90)
    return g


def search(lo,hi,other):
    stats=Counter()
    examples=set()
    first=tuple(block_box(lo,hi,True))
    second=tuple(block_box(2,other,False))
    print("BATCH",lo,hi,other,"first",first,"second count",len(second),flush=True)
    for a0,b0 in product(first,second):
        m,n=norm(a0),norm(b0)
        if gcd(m,n)!=1:
            stats["excluded norm pair"]+=1
            continue
        stats["norm pair"]+=1
        for sa,sb in product((1,-1),repeat=2):
            a,b=(a0[0],a0[1]*sa),(b0[0],b0[1]*sb)
            C=coefficients(a,b)
            V=turn_coefficients(C)
            root_cache={}
            for p,s in LAYOUTS:
                stats["forms"]+=1
                F=quadratic(C,V,p,s)
                choices=rational_directions(*F)
                if choices is None:
                    stats["identically zero"]+=1
                    if "identically zero" not in examples:
                        examples.add("identically zero")
                        print("IDENTITY",a,b,p,s,flush=True)
                    continue
                if not choices:
                    stats["no rational direction"]+=1
                    continue
                stats["rational form"]+=1
                for D in choices:
                    stats["rational third direction"]+=1
                    if D not in root_cache:
                        root_cache[D]=fourth_roots(D,stats,"unique third")
                    for Z,r in root_cache[D]:
                        stats["third fourth powers"]+=1
                        assert area(*signed_errors(stripped(C,Z),p,s))==0
                        if "singular" not in examples:
                            examples.add("singular")
                            print("SINGULAR",a,b,p,s,"coefficients",F,"third",Z,r,
                                  "errors",signed_errors(stripped(C,Z),p,s),flush=True)
                        if gcd(r,m*n)!=1:
                            stats["third shares factor"]+=1
                            continue
                        if factors(r) is None:
                            stats["third not squarefree"]+=1
                            continue
                        stats["eligible third"]+=1
                        FX,GX=signed_errors(stripped(C,Z),p,s)
                        assert FX[0]%2 and GX[0]%2
                        horizon=directions(star(FX))
                        print("ELIGIBLE SINGULAR",a,b,p,s,"third",Z,r,
                              "fourth direction",horizon,flush=True)
                        for W,v in fourth_roots(horizon,stats,"fourth"):
                            if gcd(v,m*n*r)!=1 or factors(v) is None:
                                stats["fourth incompatible norms"]+=1
                                continue
                            stats["eligible fourth"]+=1
                            g=checker(m,n,r,v,C,Z,W,p,s)
                            print("DEGENERATE BOARD",a,b,Z,W,p,s,g,flush=True)
    print("FINAL",lo,hi,other,dict(stats),flush=True)


def control():
    b=(5,2)
    W=fourth(b)
    F=scale(star(W),3)
    G=scale(star(W),-5)
    assert area(F,G)==0 and mul(F,W)[1]==mul(G,W)[1]==0
    k=directions(star(F))
    roots=fourth_roots(k,Counter(),"control")
    assert (W,norm(b)) in roots
    print("FOURTH CONTROL",b,W,F,G,k,roots,flush=True)



def fixed_certificate():
    blocks=((13,4),(7,2),(8,3))
    assert tuple(map(norm,blocks))==(185,53,73)
    areas=[]
    for sa,sb,sc in product((1,-1),repeat=3):
        a,b,c=((z[0],z[1]*s) for z,s in zip(blocks,(sa,sb,sc)))
        C,Z=coefficients(a,b),fourth(c)
        words=stripped(C,Z)
        for p,s in LAYOUTS:
            D=area(*signed_errors(words,p,s))
            assert D
            areas.append(D)
    for prime in (127,193,241,257,509,1009,2039,65521):
        if all(a%prime for a in areas):
            print("MODULAR CONTROL",blocks,prime,len(areas),flush=True)
            break
    else:
        raise AssertionError("certificate needs another prime")
    a,b=(11,8),(3,2)
    C=coefficients(a,b)
    for p,s in LAYOUTS:
        F=quadratic(C,turn_coefficients(C),p,s)
        roots=rational_directions(*F)
        if roots and all(x and y for x,y in roots):
            print("RATIONAL SINGULAR CONTROL",a,b,p,s,F,roots,flush=True)
            for D in roots:
                errors=signed_errors(stripped(C,D),p,s)
                assert area(*errors)==0
                W=directions(star(errors[0]))
                assert all(mul(T,W)[1]==0 for T in errors)
                print("PROJECTIVE",D,W,norm(D),integer_root(norm(D)),errors,flush=True)
            break

def pattern_control():
    c=(5,2)
    a,b,d=sq(c),star(sq(c)),star(c)
    Z,W=fourth(c),fourth(d)
    C=coefficients(a,b)
    p,s=(0,1,2,3),(1,1,1,1)
    F=quadratic(C,turn_coefficients(C),p,s)
    roots=rational_directions(*F)
    assert roots and directions(Z) in roots
    assert (Z,norm(c)) in fourth_roots(directions(Z),Counter(),"third")
    f,g=signed_errors(stripped(C,Z),p,s)
    k=directions(star(f))
    assert f[0]%2 and g[0]%2 and area(f,g)==0
    assert (W,norm(d)) in fourth_roots(k,Counter(),"fourth")
    grid=checker(norm(a),norm(b),norm(c),norm(d),C,Z,W,p,s)
    assert len(set(grid))==1 and gcd(norm(a),norm(b))!=1
    print("PATTERN CONTROL",a,b,c,d,tuple(map(norm,(a,b,c,d))),
          "quadratic",F,"directions",roots,"Z,W",Z,W,"errors",f,g,
          "common square",grid[0],flush=True)

if __name__=="__main__":
    from sys import argv
    if argv[1]=="control":
        control()
    elif argv[1]=="fixed":
        fixed_certificate()
    elif argv[1]=="pattern-control":
        pattern_control()
    else:
        search(*map(int,argv[1:]))
