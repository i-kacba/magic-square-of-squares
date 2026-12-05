from itertools import product
from math import gcd, lcm
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix


def det(d, s, t, v):
    if d:
        return {(4,4):-s*v,(8,4):-v,(1,3):-s*t,(5,3):t,(7,3):t*v,
                (0,2):2*s,(8,2):-2*s,(1,1):-t*v,(3,1):-t,(7,1):s*t,
                (0,0):v,(4,0):s*v}
    return {(4,4):-2*s,(7,4):t,(0,3):s*v,(3,3):-t*v,(8,3):-v,
            (1,2):s*t,(7,2):-s*t,(0,1):v,(5,1):t*v,(8,1):-s*v,
            (1,0):-t,(4,0):2*s}


def add(a, b, scale=1):
    c = a.copy()
    for point, val in b.items():
        c[point] = c.get(point, 0) + scale * val
    return {point: val for point, val in c.items() if val}


def mul(a, b):
    c = {}
    for (x, y), v in a.items():
        for (u, w), z in b.items():
            c[x+u, y+w] = c.get((x+u, y+w), 0) + v*z
    return {point: val for point, val in c.items() if val}


def elements(F, A, B, C, D):
    cells = list(product(range(-A, B + 1), range(-C, D + 1)))
    shifts = list(product(range(-A, B - 7), range(-C, D - 3)))
    n = len(shifts)
    matrix = {}
    anchors = {}
    for x, y in cells:
        shifts_here = [(j, F[x-u, y-v]) for j, (u, v) in enumerate(shifts)
                       if (x-u, y-v) in F]
        must_vanish = (x < 0, x > 0, y < 0, y > 0)
        absent = [j for j in range(4) if must_vanish[j]]
        if not absent:
            continue
        anchor = absent[0]
        anchors[x, y] = (anchor, shifts_here)
        for other in absent[1:]:
            row = {}
            if other:
                row.update({(other-1)*n+j: val for j, val in shifts_here})
            if anchor:
                row.update({(anchor-1)*n+j: -val for j, val in shifts_here})
            if row:
                matrix[len(matrix)] = row
    dm = DomainMatrix.from_dok({(i,j):ZZ(val) for i,row in matrix.items() for j,val in row.items()},
                               (len(matrix), 3*n), ZZ)
    for row in dm.nullspace().to_list():
        presentations = [{} for _ in range(4)]
        quotients = [{}] + [{shift: row[(k-1)*n+j] for j,shift in enumerate(shifts)
                             if row[(k-1)*n+j]} for k in range(1,4)]
        for (x,y), (anchor, shifts_here) in anchors.items():
            if anchor:
                coefficient = -sum(row[(anchor-1)*n+j]*val for j,val in shifts_here)
                if coefficient:
                    presentations[0][x,y] = coefficient
        if not presentations[0]:
            continue
        for k in range(1,4):
            presentations[k] = add(presentations[0], mul(F, quotients[k]))
        scale = gcd(*(val for d in presentations+quotients for val in d.values()))
        presentations, quotients = ([{p:int(v//scale) for p,v in d.items()} for d in group]
                                    for group in (presentations, quotients))
        assert all(all((x>=0,x<=0,y>=0,y<=0)[j] for x,y in a)
                   for j,a in enumerate(presentations))
        yield presentations, quotients


def cost(result):
    representations, quotients = result
    return (min(sum(abs(v) for v in p.values()) for p in representations),
            sum(len(p) for p in representations + quotients),
            sum(sum(abs(v) for v in p.values()) for p in representations))


if __name__ == '__main__':
    for d, s, t, v in product((False,True), (1,-1), (1,-1), (1,-1)):
        F = det(d,s,t,v)
        best = min((z for a in range(10) for c in range(6)
                    for z in elements(F,a,9-a,c,5-c)), key=cost, default=None)
        print(d,s,t,v, 'no hit' if best is None else (cost(best),best), flush=True)
