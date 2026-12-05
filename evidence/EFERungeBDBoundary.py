"""Sieve from single-coordinate boundary values, before full resultants."""
from itertools import product
from sympy import I, QQ, Poly, factorint, resultant, symbols
from EFERungeBDExplicit import explicit, gaussian_orientations

x,y=symbols('x y')


def boundary(d,s,t,v):
    k,H,F,reps=explicit(d,s,t,v)
    xface = sum(c*y**j for (i,j),c in reps[0].items() if i==0)
    yface = sum(c*x**i for (i,j),c in reps[2].items() if j==0)
    if d:
        a=16*(2-v)
        R1=2*s*y*y+v
        R2=x**4+s
        m=(2-v)*(96-64*s*v-v)-1
        E=a-s*a*v//2+7*s*v
        G=-s*a+7*a*v//2+v-4
        V1=-s*v*m*y/2
        V2=t*(E*x+G*x**3)
    else:
        R1=y*y+s
        R2=2*s*x**3-t
        V1=44*t*v+(22 if s==1 else 8)*t*y
        V2=15*t*v+v*(140-3*s)*x/4+2*s*t*v*(21+12*s)*x*x
    for var, edge, actual, expect in ((y,R1,xface,V1),(x,R2,yface,V2)):
        shift=max((0,*(-int(m.as_powers_dict().get(var,0)) for m in actual.expand().as_ordered_terms())))
        assert Poly(((actual-expect)*var**shift).expand(),var,domain=QQ).rem(Poly(edge,var,domain=QQ)).is_zero
    return H,F,R1,R2,V1,V2


def split_square_divisors(n):
    assert n != 0
    return {int(p) for p,e in factorint(abs(int(n))).items() if p%4==1 and e>=2}


def phase(p):
    return {a**4/p**2 for a in gaussian_orientations(p)}


if __name__ == '__main__':
    from sys import argv
    for d,s,t,v in product((False,True),(1,-1),(1,-1),(1,-1)):
        if len(argv)>1 and d!=bool(int(argv[1])):
            continue
        H,F,R1,R2,V1,V2=boundary(d,s,t,v)
        exprF=sum(a*x**i*y**j for (i,j),a in F.items())
        b=sum(abs(a) for a in H.values())
        r0=sum(H.values())
        print('D' if d else 'B',s,t,v,'mass',b,'at1',r0,flush=True)
        for w in range(-b+(r0+b)%64,b+1,64):
            P=split_square_divisors(resultant(R1,w-V1,y).as_numer_denom()[0])
            R=split_square_divisors(resultant(R2,w-V2,x).as_numer_denom()[0]) if P else set()
            survivors = [(p,r,a,c) for p,r in product(P,R) if p!=r
                         for a,c in product(phase(p),phase(r)) if exprF.subs({x:a,y:c}).expand()==0]
            print(w,sorted(P),sorted(R),survivors,flush=True)
