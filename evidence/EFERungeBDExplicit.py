"""Explicit four-chart functions and exact eliminations for the B/D determinants."""
from itertools import product
from math import gcd, isqrt
from sympy import I, Poly, ZZ, factorint, resultant, symbols
from sympy.ntheory import sqrt_mod
from EFERungeBDSearch import add, det, mul


def reflect(f):
    return {(-i,-j):a for (i,j),a in f.items()}


def shift(f, n, m):
    return {(i+n,j+m):a for (i,j),a in f.items()}


def explicit(d,s,t,v):
    if d:
        k = 4
        alpha = 16*(2-v)
        mid = alpha*(s*v+2)
        a = {(0,0):alpha*v,(0,2):2*s*alpha,(1,1):-alpha*t*v//2,
             (2,0):4*s,(2,2):4,(3,1):-t*(alpha+s*v)}
        center = {(4,0):mid,(4,2):mid}
        qx = {(0,0):alpha,(1,1):alpha*t//2,
              (2,0):2*s+alpha*s*v//8,(2,2):alpha//4,
              (3,1):s*t+alpha*s*t*v//8,(3,3):alpha*t//8}
        qy = {(0,0):alpha,(2,0):4*s*v,(4,0):2*v*alpha}
    else:
        k = 3
        mid = -3*t*(4*s+1)
        a = {(0,0):6,(0,2):6*s,(1,0):8*s*t,(1,1):12*s*t*v,
             (1,2):8*t,(2,0):-4*s,(2,1):16*v,(2,2):-16}
        center = {(3,0):mid,(3,2):mid}
        qx = {(0,-1):6*v,(1,-1):8*s*t*v,(1,-2):6*t,
              (2,-1):-16*s*v,(2,-2):8*s,(2,-3):6*v}
        qy = {(-1,0):-6*t,(0,0):-8*s,(1,0):4*s*t,(2,0):3}
    H = add(add(a,shift(reflect(a),2*k,2)),center)
    F = det(d,s,t,v)
    xplus = shift(add(H,mul(F,qx),-1),-k,-1)
    yplus = shift(add(H,mul(F,qy),-1),-k,-1)
    reps = [xplus, reflect(xplus), yplus, reflect(yplus)]
    assert all(all((i,-i,j,-j)[a]>=0 for i,j in rep) for a,rep in enumerate(reps))
    assert all(shift(reflect(F),8,4)[p]==-a for p,a in F.items())
    assert H == shift(reflect(H),2*k,2)
    return k, H, F, reps


x, y = symbols('x y')


def gaussian_orientations(p):
    """Use the square roots of -1 and Euclidean remainder (Cornacchia)."""
    for u in sqrt_mod(-1, p, all_roots=True):
        j,k = p,u
        while k*k>p:
            j,k=k,j%k
        v = isqrt(p-k*k)
        if k*k+v*v==p:
            return {k+I*v,k-I*v}
    raise ArithmeticError(f'No split for {p}')


def phase_roots(poly):
    """A primitive a^4 / p² forces p² to divide both endpoints of a factor."""
    candidates = set()
    evidence = []
    for f, m in poly.factor_list()[1]:
        if f.TC() == 0:
            continue
        edge = gcd(int(f.TC()), int(f.LC()))
        primes = tuple(int(p) for p,m in factorint(edge).items() if p%4==1 and m>=2)
        evidence.append((f.degree(),m,edge,primes))
        for p in primes:
            for a in gaussian_orientations(p):
                z = (a**4).expand()/p**2
                if f.eval(z).expand()==0:
                    candidates.add((p,z))
    return candidates, evidence


def isolate(k, H, F):
    B = sum(abs(c) for c in H.values())
    R = sum(H.values())
    exprF = Poly.from_dict(F,(x,y),domain=ZZ).as_expr()
    for w in range(-B+(R+B)%64,B+1,64):
        exprH = Poly.from_dict(H,(x,y),domain=ZZ).as_expr()-w*x**k*y
        rx = Poly(resultant(exprF,exprH,y),x,domain=ZZ)
        ry = Poly(resultant(exprF,exprH,x),y,domain=ZZ)
        if rx.is_zero or ry.is_zero:
            print('ZERO_RESULTANT',w,flush=True)
            continue
        xs, xe = phase_roots(rx)
        ys, ye = phase_roots(Poly(ry.as_expr().subs(y,x),x))
        solutions = [(p,r,a,c) for (p,a),(r,c) in product(xs,ys) if p!=r
                     and exprF.subs({x:a,y:c}).expand()==0
                     and exprH.subs({x:a,y:c}).expand()==0]
        print('value',w,'xedges',xe,'yedges',ye,'phase_x',xs,'phase_y',ys,
              'solutions',solutions,flush=True)


if __name__ == '__main__':
    import sys
    for d,s,t,v in product((False,True),(1,-1),(1,-1),(1,-1)):
        if len(sys.argv)>1 and d!=bool(int(sys.argv[1])):
            continue
        k,H,F,reps = explicit(d,s,t,v)
        print('D' if d else 'B',s,t,v,'B=',sum(abs(c) for c in H.values()),
              'h(1,1)=',sum(H.values()), flush=True)
        print('rep_sizes',list(map(len,reps)),flush=True)
        isolate(k,H,F)
