"""Integral character complexes after inverting 2. Each row generates a boundary."""
from wiring import inputs,wiring
from collections import Counter
import sys
def smith(a,n):
    # Euclidean integer elimination. If a pivot does not divide the remaining
    # rectangle, add an offending row and restart to shrink the pivot.
    k=0; m=len(a); diag=[]
    while k<min(n,m):
        loc=next(((i,j) for i in range(k,m) for j in range(k,n) if a[i][j]),None)
        if loc is None:break
        i,j=loc; a[k],a[i]=a[i],a[k]
        for row in a:row[k],row[j]=row[j],row[k]
        while True:
            for i in range(k+1,m):
                if a[i][k]:
                    f=a[i][k]//a[k][k]; a[i]=[x-f*y for x,y in zip(a[i],a[k])]
                    if a[i][k]: a[i],a[k]=a[k],a[i]; break
            else:
                for j in range(k+1,n):
                    if a[k][j]:
                        f=a[k][j]//a[k][k]
                        for row in a: row[j]-=f*row[k]
                        if a[k][j]:
                            for row in a:row[k],row[j]=row[j],row[k]
                            break
                else:
                    i=next((i for i in range(k+1,m) if any(x%a[k][k] for x in a[i][k+1:])),None)
                    if i is None:break
                    a[k]=[x+y for x,y in zip(a[k],a[i])]
        diag.append(abs(a[k][k])); k+=1
    return diag
def run(name):
    lines=inputs()[name]; n=len(lines); rel=[r for r in wiring(lines)[2] if len(r)>2]; total=0; tors=Counter(); pos=[]
    for t in range(1,1<<n):
        support=[i for i in range(n) if t>>i&1]; basis=support[1:]; rows=[]
        for r in rel:
            x=[0]*n; s=1
            for v in r:
                v-=1
                if t>>v&1:x[v]+=s;s=-s
            assert s==1 and sum(x)==0
            row=[x[i] for i in basis]
            if any(row):rows.append(row)
        d=smith(rows,len(basis)); free=len(basis)-len(d); total+=free
        if free:pos.append((tuple([i+1 for i in support]+([0] if len(support)%2 else [])),free))
        for v in d:
            while not v%2:v//=2
            if v>1:tors[v]+=1
    print(name,'b1',total,'odd torsion cyclic summands',tors,'positive supports (0 infinity)',pos)
if __name__=='__main__':
    for name in sys.argv[1:] or inputs():run(name)
