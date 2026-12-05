"""Compute integral 2-primary invariants via bit-sliced RS over Z/2^k."""
from wiring import inputs,wiring
from collections import deque
import sys
def run(name,k):
    lines=inputs()[name]; n=len(lines); rel=[r for r in wiring(lines)[2] if len(r)>2]; N=1<<n
    # Edge 0 on the canonical maximal tree, otherwise a signed generator.
    edges=[[0]*N for _ in range(n)]; count=0
    for v in range(N):
        for i in range(n):
            w=v^(1<<i)
            if w<=v or w^(w&-w)==v:continue
            count+=1;edges[i][v]=count;edges[i][w]=-count
    assert count==N*n//2-N+1
    levels=[{} for _ in range(k)]
    def insert(z,lev=0):
        while lev<k:
            x=z[0]
            if not x:z=z[1:];lev+=1;continue
            i=x.bit_length()-1; bank=levels[lev]
            if i not in bank:
                bank[i]=z
                # Close the lattice under doubling. At the final level it is zero.
                z=z[:-1];lev+=1;continue
            w=bank[i]
            if len(z)==1:z=(x^w[0],)
            elif len(z)==2:z=(x^w[0],z[1]^w[1]^(x&w[0]))
            else:
                carry=0; new=[]
                for a,b in zip(z,w):
                    c=a^b;new.append(c^carry);carry=(a&b)|(c&carry)
                z=tuple(new)
    for r in rel:
        for v in range(N):
            u=v; coeff={}
            for s in r:
                g=s-1; e=edges[g][u]; u^=1<<g
                if e:
                    j=abs(e)-1; coeff[j]=coeff.get(j,0)+(1 if e>0 else -1)
            assert u==v; insert(tuple(sum(1<<j for j,c in coeff.items() if c>>b&1) for b in range(k)))
    print(name,'2-adic surviving graded dimensions', [count-len(b) for b in levels])
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
