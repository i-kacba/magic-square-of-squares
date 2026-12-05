from fractions import Fraction as Q
from math import isqrt


def root(x):
    x = Q(x)
    if x < 0:
        return None
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    return Q(a,b) if a*a == x.numerator and b*b == x.denominator else None


def doubled(u, x, y):
    m = (3*x*x+2*(1+u*u)*x+u*u)/(2*y)
    return m*m-(1+u*u)-2*x


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n%p == 0:
            yield p
            while n%p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def seed():
    # Four small rational parameters of the first edge square-pair conic.
    for s in (Q(2,3),Q(1,4),Q(1,6),Q(1,7)):
        u = 4*s*(1-s*s)/(1+s*s)**2
        a,c = u.numerator,u.denominator
        divs = [1]
        for p in prime_factors(a*c):
            divs += [p*d for d in divs]
        for d in sorted(divs):
            for r in range(1,isqrt(2*c*c//d)+1):
                X = d*r*r
                R = X*(X+c*c)*(X+a*a)
                Y = isqrt(R)
                if Y*Y != R:
                    continue
                x,y = Q(X,c*c), Q(Y,c**3)
                z = doubled(u,x,y)
                if z > 0 and z != u:
                    print(f'SEED parameter={s} u={u} integral=({X},{Y}) curve_x={x} curve_y={y} doubled_x={z}', flush=True)
                    return u,z
        print(f'NO_SEED parameter={s} u={u} 0<X<={2*c*c} squareclasses={len(divs)}', flush=True)
    raise SystemExit('No nondegenerate seed in the prescribed integral ranges')


def main():
    u,X = seed()
    A,B,C,M = (root(t) for t in (X,X+1,X+u*u,1-u*u))
    assert A and B and C and M
    x,y,z,w = C/B, M/B, u*B/C, M*A/C
    assert x*x+y*y == z*z+w*w == 1 and x*z == u
    v = y*w
    assert 0<u and 0<v and u+v<1 and u not in (v,2*v,v/2)
    a,b,c,d = 1-u-v,1-u+v,1+u-v,1+u+v
    assert (a*b,c*d,a*c,b*d) == ((x-z)**2,(x+z)**2,(y-w)**2,(y+w)**2)
    edges = tuple(root(q) for q in (1-u,1+u,1-v,1+v))
    corners = tuple(root(q) for q in (a,b,c,d))
    print(f'CIRCLES x,y,z,w={(x,y,z,w)}')
    print(f'LIFT u={u} v={v} edges={edges} corners={corners} AC={a*c} AC_root={root(a*c)}')
    box = ((1+u,1-u-v,1+v),(1+v-u,Q(1),1+u-v),(1-v,1+u+v,1-u))
    sums = [sum(row) for row in [*box,*zip(*box),[box[i][i] for i in range(3)],[box[i][2-i] for i in range(3)]]]
    assert sums == [3]*8 and len({z for row in box for z in row}) == 9
    if all(r is not None for r in edges+corners):
        print(f'WITNESS {box} sums={sums}', flush=True)


if __name__ == '__main__':
    main()
