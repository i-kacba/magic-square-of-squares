"""Exact rational sections at one physical residual-core cross ratio."""

from collections import Counter
from fractions import Fraction
from math import gcd

from WitnessCoreTwoRows import LINES, physical, square_root

U,V = 10295,8119
Q = Fraction(U,V)
R = Q*Q
SQUARES7 = frozenset(x*x%7 for x in range(7))


def square(x):
    return square_root(x.numerator) is not None and square_root(x.denominator) is not None


def section(t):
    x = 4*t*(1-t*t)/(1+t*t)**2
    d = R*(1-x)-1
    if not d:
        return None
    y = (R-1)*(1-x)/d
    return x,y


def grid(x,y):
    return ((1-x-y,1-x,1-x+y),(1-y,1,1+y),(1+x-y,1+x,1+x+y))


def lift(x,y):
    if abs(x)+abs(y)>=1:
        return None,0
    values = physical(grid(x,y))
    if len(set(values))!=9:
        return None,0
    assert U*U*(1-x)*(1-y)==V*V*(1-x-y)
    assert all(sum(values[j] for j in line)==3 for line in LINES)
    roots = tuple(square(x) for x in values)
    return values,sum(roots)


def report(values):
    from math import lcm

    factor = lcm(*(x.denominator for x in values))
    # Multiplying by the square of a common denominator gives integral entries.
    entries = tuple(int(x*factor*factor) for x in values)
    roots = tuple(square_root(v) for v in entries)
    if all(r is not None for r in roots):
        g = gcd(*roots)
        roots = tuple(r//g for r in roots)
        entries = tuple(r*r for r in roots)
        assert len(set(entries))==9 and all(r>0 for r in roots)
        assert all(sum(entries[j] for j in line)==3*entries[4] for line in LINES)
    return entries,roots


def control():
    m,a,b = 525625,401016,-122400
    arows = tuple(tuple(m+(i-1)*a+(j-1)*b for j in range(3)) for i in range(3))
    h = tuple(tuple(square_root(v) for v in row) for row in arows)
    assert h[:2]==((497,353,47),(805,725,635))
    assert Fraction(h[0][0]*h[1][1],h[0][1]*h[1][0])==Q
    values,n = lift(Fraction(a,m),Fraction(b,m))
    assert values is not None and n==6
    board = physical(arows)
    assert all(sum(board[j] for j in line)==3*m for line in LINES)
    assert sum(square_root(v) is not None for v in board)==6
    assert (U*pow(V,-1,7))**2%7==4
    local = [(a,b) for a in range(7) for b in range(7)
             if all((1+i*a+j*b)%7 in SQUARES7 for i in (-1,0,1) for j in (-1,0,1))]
    assert all(a==0 or b==0 for a,b in local)
    assert (2-4)%7 not in SQUARES7
    print("CONTROL",Q,"offsets",a,b,"entries",board,"roots",physical(h),
          "sum",3*m,"mod 7 all-square offsets",local,flush=True)
    t = Fraction(1,4)
    x,y = section(t)
    vals,n = lift(x,y)
    assert vals is not None and square(1-x) and square(1+x)
    print("RATIONAL PARAMETER CONTROL",t,"offsets",x,y,"square count",n,
          "normalized board",vals,flush=True)


def scan(cap):
    stats = Counter()
    best = None
    extra = []
    for d in range(1,cap+1):
        for k in range(-cap,cap+1):
            if gcd(k,d)!=1:
                continue
            stats["primitive finite parameters"] += 1
            point = section(Fraction(k,d))
            if point is None:
                stats["pole"] += 1
                continue
            vals,n = lift(*point)
            if vals is None:
                continue
            stats["positive distinct"] += 1
            stats[f"{n} squares"] += 1
            if n>3:
                extra.append((k,d,n,point))
            if best is None or n>best[0]:
                best = (n,k,d,point)
            if n==9:
                entries,roots = report(vals)
                print("WITNESS",entries,"roots",roots,"sum",3*entries[4],flush=True)
                raise SystemExit(90)
    print("SECTION",Q,"height",cap,dict(stats),"best",best,"extra square parameters",extra,flush=True)


if __name__=="__main__":
    from sys import argv

    command,*args = argv[1:]
    if command=="control":
        control()
    elif command=="scan":
        scan(int(args[0]))
    else:
        raise SystemExit("expected control or scan")
