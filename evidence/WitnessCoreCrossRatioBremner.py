"""Bremner cross-ratio fibre and simultaneous companion tests."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import sys

from sympy import factorint

from WitnessCoreCrossRatio import grid, report, square
from WitnessCoreTwoRows import LINES, physical, square_root

U,V = 1955,15293
Q = Fraction(U,V)
R = Q*Q
M,A,B = 180625,41496,138600


def marked_ratio(x,y):
    values = grid(x,y)
    four = (values[0][0],values[1][1],values[0][1],values[1][0])
    if not all(square(z) for z in four):
        return None
    h0,h1,h2,h3 = (Fraction(square_root(z.numerator),square_root(z.denominator)) for z in four)
    return h0*h1/(h2*h3)


def support(q):
    u,v = factorint(q.numerator),factorint(q.denominator)
    numerator_ok = all(p%8!=3 for p in u)
    denominator_four_ok = all(p%4==1 for p in v)
    denominator_eight_ok = all(p%8==1 for p in v)
    return (u,v),(numerator_ok,denominator_four_ok,denominator_eight_ok)


def catalogue():
    sys.path.insert(0,str(Path(__file__).with_name("witness")))
    import double_seed as ds

    seeds = [(ds.BRE,"Bremner"),*ds.catalogue()]
    census = Counter()
    ratios = set()
    for (x,y),source in seeds:
        values = physical(grid(x,y))
        assert min(values)>0 and len(set(values))==9
        assert all(sum(values[j] for j in line)==3 for line in LINES)
        score = sum(square(v) for v in values)
        census[score] += 1
        if score<7:
            continue
        for a,b in ds.orientations(x,y):
            q = marked_ratio(a,b)
            if q is not None:
                ratios.add(q)
                print("MARKER",source,score,(a,b),q,support(q),flush=True)
    assert census=={6:98,7:1} and ratios=={Q,Fraction(44795,42149)}
    print("CATALOGUE",len(seeds),dict(census),"defined ratios",sorted(ratios),flush=True)


def section(t):
    y = 4*t*(1-t*t)/(1+t*t)**2
    d = R*(1-y)-1
    if not d:
        return None
    return (R-1)*(1-y)/d,y


def residues(p):
    sq = {a*a%p for a in range(p)}
    allowed = [a for a in range(p) if (1+a)%p in sq and (1-a)%p in sq]
    rel = U*U*pow(V*V,-1,p)%p
    native = [(a,b) for a,b in product(allowed,repeat=2)
              if (a+b)%p in allowed and (a-b)%p in allowed
              and (rel*(1-a)*(1-b)-(1-a-b))%p==0]
    left = [(a,b) for a,b in native if (2-rel*(1-a))%p in sq]
    right = [(a,b) for a,b in native if (2-rel*(1-b))%p in sq]
    joint = sorted(set(left)&set(right))
    print("RESIDUES",p,"R",rel,"native",native,"first",left,"second",right,"joint",joint,flush=True)
    return native,left,right,joint


def control():
    x,y = Fraction(A,M),Fraction(B,M)
    roots = tuple(tuple(square_root(int(z*M)) for z in row) for row in grid(x,y))
    assert roots==((23,373,527),(205,425,565),(289,None,None))
    assert marked_ratio(x,y)==Q and support(Q)[1]==(True,True,False)
    board = tuple(int(z*M) for z in physical(grid(x,y)))
    assert min(board)>0 and len(set(board))==9
    assert all(sum(board[j] for j in line)==3*M for line in LINES)
    assert section(Fraction(2,9))==(x,y)
    print("CONTROL",Q,"offsets",A,B,"entries",board,"roots",physical(roots),
          "sum",3*M,"parameter",Fraction(2,9),"sieves",support(Q),flush=True)
    assert residues(47)==([(0,1),(1,0)],[(1,0)],[(0,1)],[])
    assert residues(43)[0]==[]


def scan(cap):
    stats = Counter()
    near = []
    for d in range(1,cap+1):
        for k in range(-cap,cap+1):
            if gcd(k,d)!=1:
                continue
            stats["primitive finite parameters"] += 1
            point = section(Fraction(k,d))
            if point is None:
                continue
            x,y = point
            if abs(x)+abs(y)>=1:
                continue
            values = physical(grid(x,y))
            if len(set(values))!=9:
                continue
            stats["positive distinct"] += 1
            assert U*U*(1-x)*(1-y)==V*V*(1-x-y)
            assert all(sum(values[j] for j in line)==3 for line in LINES)
            first,second = square(2-R*(1-x)),square(2-R*(1-y))
            if first and second:
                stats["both companion squares"] += 1
            n = sum(square(z) for z in values)
            stats[f"{n} squares"] += 1
            if n>3:
                near.append((k,d,n,point,(first,second)))
            if n==9:
                assert first and second
                entries,roots = report(values)
                print("WITNESS",entries,"roots",roots,"sum",3*entries[4],flush=True)
                raise SystemExit(90)
    print("SECTION",Q,"height",cap,dict(stats),"extra square parameters",near,flush=True)


if __name__=="__main__":
    command,*args = sys.argv[1:]
    if command=="catalogue":
        catalogue()
    elif command=="control":
        control()
    elif command=="scan":
        scan(int(args[0]))
    else:
        raise SystemExit("expected catalogue, control or scan")
