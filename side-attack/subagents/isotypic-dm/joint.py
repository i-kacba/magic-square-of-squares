"""Exact character projection for Ge's B-null theorem on the two elliptic families."""
from collections import Counter
from itertools import product
def mask(s): return sum(1<<(ord(c)-65) for c in s)
a=list(map(mask,'A AB CDF CDE GFC HED'.split()))
b=list(map(mask,'C CD ABG ABE FGA HEB'.split()))
bad=[]
for am,bm in product(range(1,64),repeat=2):
    mult=Counter(x^y for i,x in enumerate(a) for j,y in enumerate(b) if am>>i&1 and bm>>j&1)
    if 1 not in mult.values():bad.append((am,bm))
assert bad==[(10,10),(17,17)]
print('supports without a unique product character:',bad)
