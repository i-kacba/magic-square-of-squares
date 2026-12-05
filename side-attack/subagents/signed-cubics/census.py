"""Exhaustive signed cubic census. Coordinates are coefficients of m,a,b."""
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path

def add(x, y): return tuple(i+j for i,j in zip(x,y))
def sub(x, y): return tuple(i-j for i,j in zip(x,y))
def negative(x): return tuple(-i for i in x)

signed = set(product((-1,1), range(-1,2), range(-1,2)))
def square_orbit(rs):
    for swap,s,t in product((False,True),(-1,1),(-1,1)):
        yield tuple(sorted((k,s*(j if swap else i),t*(i if swap else j)) for k,i,j in rs))

def forced(rs):
    pts = []
    for z in sorted(add(rs[0], e) for e in signed):
        d = tuple(sub(z,r) for r in rs)
        if all(e in signed for e in d) and d[0][0]*d[1][0]*d[2][0] == 1:
            pts.append(z)
    return pts

def geometry(rs):
    if rs[0][0]==rs[2][0]:
        f,g=sub(rs[1],rs[0]),sub(rs[2],rs[0]); span=f[1]*g[2]-f[2]*g[1]
        return 'constant j, offset twist' if not span else 'slope a/b, offset twist'
    s=rs[0] if rs[1][0]==rs[2][0] else rs[2]
    p,q=(r for r in rs if r!=s)
    f,g=sub(p,s),sub(q,s)
    if f[1]*g[2]!=f[2]*g[1]: return 'two parameters, Legendre twist'
    i,j = sub(p,q)[1:]
    return 'one parameter '+str((i,j))

def row_record(rs):
    return (len(forced(rs)),len(set(square_orbit(rs))),geometry(rs),rs,forced(rs))

if __name__=='__main__':
    rows=[row_record(rs) for rs in combinations(sorted(signed),3) if rs==min(square_orbit(rs))]
    rows.sort(key=lambda row:(-row[0],row[3]))
    print('orbit histogram',sorted(Counter(row[0] for row in rows).items()))
    print('raw monic histogram',sorted((i,sum(row[1] for row in rows if row[0]==i)) for i in set(row[0] for row in rows)))
    for row in rows:
        if row[0]>=6: print(*row)
    with Path(__file__).with_name('census.tsv').open('w',newline='') as f:
        out=csv.writer(f,delimiter='\t'); out.writerow(('abscissae','orbit size','dependence','roots','forced x')); out.writerows(rows)
