"""Exact prime characters for all zero pairs of any six-to-nine-square mask."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from catalogue import CELLS, SYMMETRIES, shape

MOD24 = (1,5,7,11,13,17,19,23)
# Values for (-1/p), (2/p), (3/p) index by the residue modulo 24.
SIGNS = {r:((-1)**((r-1)//2), 1 if r%8 in (1,7) else -1, 1 if r%12 in (1,11) else -1) for r in MOD24}


def symbol(n,r):
    s,t,u=SIGNS[r]
    result=1
    if n<0:
        result=s
        n=-n
    while n%2==0:
        n//=2
        result*=t
    while n%3==0:
        n//=3
        result*=u
    assert n==1
    return result


def cross(i,j):
    x,y=CELLS[i];u,v=CELLS[j]
    a=(x*v-y*u,y-v,u-x)
    g=gcd(*a)
    return tuple(x//g for x in a)


def possible(mask):
    result=defaultdict(set)
    points=[i for i in range(9) if mask>>i&1]
    for i,j in combinations(points,2):
        m,a,b=cross(i,j)
        values={i:m+a*x+b*y for i,(x,y) in enumerate(CELLS)}
        z=sum(1<<i for i,n in values.items() if n==0)
        nz=[values[i] for i in points if values[i]!=0]
        tracks={r for r in MOD24 if len({symbol(n,r) for n in nz})==1}
        result[z].update(tracks)
    return result


def label(mask):
    return ''.join(chr(65+i) for i in range(9) if mask>>i&1)


def main():
    print('Full grid: actual zero masks, D4 representatives, and residues of p modulo 24')
    report=defaultdict(list)
    for mask,allowed in possible(511).items():
        report[shape(mask),tuple(sorted(allowed))].append(label(mask))
    for (_,allowed),names in sorted(report.items()):
        print(' '.join(sorted(names)),allowed)
    print('Six-square templates: for each pair, permitted residues of p mod 24')
    for s in sorted({shape(sum(1<<i for i in idx)) for idx in combinations(range(9),6)}):
        mask=sum(1<<i for i,b in enumerate(s) if b=='1')
        counts=Counter(tuple(sorted(v)) for v in possible(mask).values())
        print(s,dict(sorted(counts.items())))


if __name__=='__main__':
    main()
