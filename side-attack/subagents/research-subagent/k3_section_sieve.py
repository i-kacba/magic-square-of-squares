"""Eliminate common-neighbour pairs on the marked rank-one edge (1,7)."""
from k3_orbits import plus
from math import isqrt
from sys import argv

def section_sieve(bound=10001):
    indices=list(range(3,bound+1,2)); size=2*len(indices)
    full=(1<<size)-1
    rows=[full^((1<<(i+1))-1) for i in range(size)]
    print('candidate pairs',sum(row.bit_count() for row in rows),flush=True)
    for p in range(5,10000,2):
        if 7*48%p==0 or any(p%i==0 for i in range(2,isqrt(p)+1)): continue
        a=(50,49); P=(1,10%p); step=plus(P,P,a,p)
        orbit=[P]; Q=plus(P,step,a,p)
        while Q!=P:
            orbit.append(Q); Q=plus(Q,step,a,p)
        xs=[]; buckets={}
        for i,m in enumerate(indices):
            A=orbit[((m-1)//2)%len(orbit)]
            v=None if A is None else A[0]
            w=0 if v is None else None if v==0 else 49*pow(v,-1,p)%p
            for k,val in enumerate((v,w),2*i):
                xs.append(val); buckets[val]=buckets.get(val,0)|(1<<k)
        good={2*(j*j%p)%p for j in range(p)}
        allowed={u:sum(mask for v,mask in buckets.items() if u is None or v is None or (u+v)%p in good) for u in buckets}
        for i,u in enumerate(xs): rows[i]&=allowed[u]
        count=sum(row.bit_count() for row in rows)
        if p in (13,43,103,251,503,997) or not count: print('after prime',p,'survivors',count,flush=True)
        if not count: return
    print('left',sum(row.bit_count() for row in rows))
if __name__=='__main__': section_sieve(int(argv[1]) if len(argv)>1 else 10001)
