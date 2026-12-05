"""Reidemeister-Schreier using spanning-tree edge generators for involutions."""
from wiring import inputs,wiring
from collections import Counter,deque
import sys
def rowadd(x,b):
    while x:
        k=x.bit_length()-1
        if k not in b: b[k]=x; return True
        x^=b[k]
    return False
def quotient(basis,cols):
    f=[i for i in range(cols) if i not in basis]; conv={}
    for i in range(cols):
        if i not in basis: conv[i]=1<<f.index(i)
        else:
            x=basis[i]^(1<<i); v=0
            while x:
                j=(x&-x).bit_length()-1; x^=1<<j; v^=conv[j]
            conv[i]=v
    return [conv[i] for i in range(cols)],len(f)
def rs(n,rel,action,points,P=2):
    edges={}; count=0; tree={0}; todo=deque([0])
    while todo:
        v=todo.popleft()
        for g in range(n):
            w=action(v,g)
            if (v,g) in edges: continue
            if w not in tree:
                tree.add(w); todo.append(w); e=0
            else: count+=1; e=count
            edges[v,g]=e; edges[w,g]=-e
    assert len(tree)==len(points)
    b={}
    for w in rel:
        if len(w)<=2: continue
        for v in points:
            curr=v; x=0 if P==2 else {}
            for s in w:
                g=s-1; e=edges[curr,g]; curr=action(curr,g)
                if e:
                    i=abs(e)-1
                    if P==2: x^=1<<i
                    else:
                        x[i]=(x.get(i,0)+(1 if e>0 else -1))%P
                        if not x[i]: del x[i]
            assert v==curr
            if P==2: rowadd(x,b)
            else:
                while x:
                    i=max(x); a=x[i]
                    if i not in b:
                        h=pow(a,-1,P); b[i]={j:c*h%P for j,c in x.items()}; break
                    for j,c in b[i].items():
                        val=(x.get(j,0)-a*c)%P
                        if val: x[j]=val
                        elif j in x: del x[j]
    return count-len(b)
def comm_data(n,rel):
    pairs={(i,j):k for k,(i,j) in enumerate((i,j) for i in range(n) for j in range(i))}; b={}
    def evalw(w):
        a=z=0
        for g in w:
            j=g-1
            for i in range(j+1,n):
                if a>>i&1: z^=1<<pairs[i,j]
            a^=1<<j
        assert not a; return z
    for w in rel: rowadd(evalw(w),b)
    c,d=quotient(b,len(pairs)); return {(i,j):c[k] for (i,j),k in pairs.items()},d
if __name__=='__main__':
    for name in sys.argv[1:] or ['generic','quadrilateral','nine']:
        l=inputs()[name]; n=len(l); rel=wiring(l)[2]; C,d=comm_data(n,rel); print(name,'affine involutions',n,'class2 comm dim',d,'comm',C,flush=True)
        if n<12:
            for p in (2,3,5): print('RS',p,rs(n,rel,lambda v,g:v^(1<<g),range(1<<n),p),flush=True)
