from itertools import combinations
from wiring import grid,wiring,inputs
from rs import comm_data,rs
def determinant(x,y,z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1])+x[1]*(y[2]*z[0]-y[0]*z[2])+x[2]*(y[0]*z[1]-y[1]*z[0]))
def copies(lines):
    triples=[frozenset(t) for t in combinations(range(len(lines)),3) if not determinant(*(lines[i] for i in t))]
    for l in combinations(range(len(lines)),6):
        t=[s for s in triples if s.issubset(l)]
        if len(t)==4 and all(sum(v in s for s in t)==2 for v in l) and all(len(a&b)==1 for a,b in combinations(t,2)):yield l
def verify_control():
    l=inputs()['quadrilateral']; n=len(l); rel=wiring(l)[2]; C,d=comm_data(n,rel)
    b=[[0]*n for _ in range(1<<n)]
    for x,row in enumerate(b):
        for (i,j),v in C.items():
            if x>>i&1:row[j]^=v
    for char in range(1,1<<d):
        def step(x,g):return x^(1<<g)^(((b[x%32][g]&char).bit_count()%2)<<n)
        print('central char',char,'b1 mod 3',rs(n,rel,step,range(1<<(n+1)),3))
    def step(x,g):return x^(1<<g)^(b[x%32][g]<<n)
    for p in (2,3,5):print('full quadrilateral class 2 kernel',p,rs(n,rel,step,range(1<<(n+d)),p))
if __name__=='__main__':
    verify_control()
    for ex in (False,True):
        print('complete quadrilaterals in',13 if ex else 9,len(list(copies([(1,0,0)]+grid(ex)))))
