from rs import *
from itertools import product,combinations
def complement_kernel(bitmask,n):
    if not bitmask: return [1<<i for i in range(n)]
    p=(bitmask&-bitmask).bit_length()-1
    return [(1<<i)|(((bitmask>>i)&1)<<p) for i in range(n) if i!=p]
def classify():
    n=8; C,d=comm_data(n,wiring(inputs()['nine'])[2]); mask=(1<<d)-1
    def form(x,y):
        z=0
        for (i,j),v in C.items():
            if (x>>i)&(y>>j)&1: z^=v
        return z
    def subtype(T):
        e={};s={}
        for i,j in combinations(T,2): rowadd(form(i,j)^form(j,i),e)
        s=e.copy()
        for v in T:rowadd(form(v,v),s)
        k=len(s)-len(e); bits=len(T)+d-len(e);return bits-2*k,k
    counts=Counter(subtype(complement_kernel(t,n)) for t in range(1,1<<n));print('index two (C2,C4)',counts)
    b=[[form(1<<i,1<<j)^form(1<<j,1<<i) for j in range(n)] for i in range(n)]; ranks=Counter()
    for t in range(1,1<<d):
        e={};
        for row in b:rowadd(sum(((v&t).bit_count()%2)<<j for j,v in enumerate(row)),e)
        ranks[len(e)]+=1
    print('central char alternating ranks',ranks)
    # Canonical row-reduced pairs of dual equations specify codimension two planes.
    counts=Counter()
    for a,b in combinations(range(1,1<<n),2):
        if b>a^b or a>a^b: continue
        T=complement_kernel(a,n); bb=sum(((b&v).bit_count()%2)<<i for i,v in enumerate(T)); U=[]
        for s in complement_kernel(bb,len(T)):
            v=0
            for i,t in enumerate(T):
                if s>>i&1:v^=t
            U.append(v)
        counts[subtype(U)]+=1
    print('normal index four (C2,C4)',counts)
if __name__=='__main__':classify()
