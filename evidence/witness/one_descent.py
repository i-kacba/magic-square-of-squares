from fractions import Fraction as Q
from math import gcd, isqrt


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    z, w = q
    if x == z:
        if y == -w:
            return None
        slope = (3*x*x+100*x+769)/(2*y)
    else:
        slope = (w-y)/(z-x)
    u = slope*slope-50-x-z
    return u, -y-slope*(u-x)


def sqrt_q(x):
    x = Q(x)
    if x < 0:
        return None
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    return Q(a,b) if a*a == x.numerator and b*b == x.denominator else None


def congruence(a, b, d, p, k):
    m = p**k
    squares = {z*z % m for z in range(m)}
    for s in range(m):
        for t in range(m):
            if s%p == t%p == 0:
                continue
            f = d*s**4+a*s*s*t*t+(b//d)*t**4
            if f%m in squares:
                return s,t
    return None


def main():
    for label,a,b,classes in (('plus',-337,20736,(2,3,6)),('isogenous',674,30625,(5,))):
        for d in classes:
            tests = ((2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(7,3),(11,1),(13,1))
            obstruction = next(((p,k) for p,k in tests if congruence(a,b,d,p,k) is None),None)
            print(f'DESCENT model={label} d={d} obstruction={obstruction}', flush=True)
    for p in (11,13,17,19,23,29,31,37,41):
        if 2*81*256*175%p:
            squares = {y*y%p:0 for y in range(p)}
            for y in range(p):
                squares[y*y%p] += 1
            count = 1+sum(squares.get(x*(x-81)*(x-256)%p,0) for x in range(p))
            print(f'TORSION good_prime={p} order={count}', flush=True)
    p=(Q(0),Q(60))
    q=None
    for n in range(1,9):
        q=add(q,p)
        x,y=q
        assert y*y == (x+9)*(x+16)*(x+25)
        u,v=(-x/(2*(x+15)),abs(y)/(4*(x+15)))
        low, high = (1-u)**2-v*v,(1+u)**2-v*v
        assert low == -x*(x+7)**2/(16*(x+15)**2)
        assert high == -x*(x+23)**2/(16*(x+15)**2)
        in_box = u>0 and v>0 and u+v<1 and u not in (v,2*v,v/2)
        checks = tuple(sqrt_q(s) for s in (1-u,1+u,1-v,1+v,low,high))
        print(f'POINT n={n} x={x} in_box={in_box} square_minus_x={sqrt_q(-x)} tests={[r is not None for r in checks]}', flush=True)
        if in_box and all(r is not None for r in checks):
            a,b,c,d=1-u-v,1-u+v,1+u-v,1+u+v
            corner_roots=tuple(sqrt_q(z) for z in (a,b,c,d))
            print(f'PARTIAL u={u} v={v} residual_AC={a*c} root={sqrt_q(a*c)} corners={corner_roots}', flush=True)
            print(f'GCD numerators={gcd(v.numerator,sqrt_q(1-u*u).numerator)}', flush=True)
            if all(r is not None for r in corner_roots):
                grid = ((1+u,1-u-v,1+v),(1+v-u,Q(1),1+u-v),(1-v,1+u+v,1-u))
                diagonals = ([grid[i][i] for i in range(3)],[grid[i][2-i] for i in range(3)])
                sums = [sum(row) for row in [*grid,*zip(*grid),*diagonals]]
                assert sums == [3]*8 and len({z for row in grid for z in row}) == 9
                print(f'WITNESS u={u} v={v} grid={grid} sums={sums}', flush=True)


if __name__ == '__main__':
    main()
