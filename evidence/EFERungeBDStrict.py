from fractions import Fraction
from itertools import product
from math import gcd
import sys

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

from EFERungeBDSearch import add, cost, det, mul


def in_quotient_box(point, box):
    x, y = point
    a, b, c, d = box
    return -a <= x <= b-8 and -c <= y <= d-4


def remainder(polynomial, F, box):
    # If a polynomial in the rectangle is divisible, the quotient's rectangle
    # is forced by the min/max x/y degrees of a product. Lex-leading reduction
    # therefore also detects divisibility by F in the full Laurent ring.
    current, rem = polynomial.copy(), {}
    i, j = max(F)
    while current:
        x, y = max(current)
        if in_quotient_box((x-i,y-j), box):
            q = {(x-i,y-j): Fraction(current[x,y], F[i,j])}
            current = add(current, mul(F,q), -1)
        else:
            rem[x,y] = current.pop((x,y))
    return rem


def solve(F, box, strict):
    a, b, c, d = box
    cells = list(product(range(-a,b+1),range(-c,d+1)))
    shifts = [p for p in cells if in_quotient_box(p,box)]
    n = len(shifts)
    matrix, anchors = {}, {}
    for x, y in cells:
        shifts_here = [(j, F[x-u, y-v]) for j, (u,v) in enumerate(shifts)
                       if (x-u,y-v) in F]
        absent = [j for j,z in enumerate((x,-x,y,-y)) if z < strict]
        if not absent:
            continue
        anchor = absent[0]
        anchors[x,y] = (anchor, shifts_here)
        for other in absent[1:]:
            row = {(other-1)*n+j: val for j,val in shifts_here}
            if anchor:
                row.update({(anchor-1)*n+j: -val for j,val in shifts_here})
            if row:
                matrix[len(matrix)] = row
    dm = DomainMatrix.from_dok({(i,j):ZZ(val) for i,row in matrix.items() for j,val in row.items()},
                               (len(matrix), 3*n), ZZ)
    for row in dm.nullspace().to_list():
        row = list(map(int,row))
        q = [{}] + [{shift: row[(k-1)*n+j] for j,shift in enumerate(shifts)
                     if row[(k-1)*n+j]} for k in range(1,4)]
        first = {}
        for (x,y), (anchor, shifts_here) in anchors.items():
            if anchor:
                coefficient = -sum(row[(anchor-1)*n+j]*val for j,val in shifts_here)
                if coefficient:
                    first[x,y] = coefficient
        if not any(point != (0,0) for point in remainder(first,F,box)):
            continue
        reps = [add(first,mul(F,qk)) for qk in q]
        scale = gcd(*(val for d in reps+q for val in d.values()))
        reps, q = ([{p:int(v//scale) for p,v in d.items()} for d in group] for group in (reps,q))
        assert all(all((x,-x,y,-y)[j] >= strict for x,y in a) for j,a in enumerate(reps))
        yield reps,q


def boxes(strict):
    # Move the chart cuts inside the support rectangle, favoring a corner.
    for w,h in ((9,5),(10,6),(12,6),(12,7),(14,8),(16,8),(18,10),(20,12)):
        if strict and w < 12:
            continue
        for a,c in ((w//2,h//2),(2,h-2),(w-2,2),(2,2),(w-2,h-2),(1,h-1),(w-1,1)):
            yield a,w-a,c,h-c


if __name__ == '__main__':
    from json import dumps
    strict = int(sys.argv[1])
    for d,s,t,v in product((False,True),(1,-1),(1,-1),(1,-1)):
        F = det(d,s,t,v)
        for box in boxes(strict):
            best = min(solve(F,box,strict),key=cost,default=None)
            if best is not None:
                print(dumps(dict(D=d,s=s,t=t,v=v,box=box,cost=cost(best),
                    repr=[[(*key,val) for key,val in sorted(p.items())] for p in best[0]],
                    quot=[[(*key,val) for key,val in sorted(p.items())] for p in best[1]])),flush=True)
                break
        else:
            print(dumps(dict(D=d,s=s,t=t,v=v,missing=True)),flush=True)
