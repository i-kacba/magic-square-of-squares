"""Independent exact upper bound: simplify a Schreier presentation of K by Tietze moves."""
from wiring import inputs,wiring,reduce,inv
from collections import Counter,defaultdict,deque
def cyclic(w):
    w=reduce(w,cyclic=True)
    if not w:return ()
    v=inv(w);return min(t[i:]+t[:i] for t in (w,v) for i in range(len(t)))
def rels(name):
    l=inputs()[name]; n=len(l); rel=wiring(l)[2]; edge={};cnt=0;N=1<<n
    for a in range(N):
        for g in range(n):
            b=a^1<<g
            if a>=b:continue
            if b^(b&-b)==a:e=0
            else:cnt+=1;e=cnt
            edge[a,g]=e;edge[b,g]=-e
    rows=set()
    for r in rel:
        for a in range(N):
            b=a;w=[]
            for s in r:
                e=edge[b,s-1];b^=1<<(s-1)
                if e:w.append(e)
            assert a==b
            w=cyclic(w)
            if w:rows.add(w)
    return set(range(1,cnt+1)),rows
def simplify(name):
    gens,rows=rels(name); print('initial',len(gens),len(rows),sum(map(len,rows)),flush=True); tab=defaultdict(set)
    for r in rows:
        for g in set(map(abs,r)):tab[g].add(r)
    longest=0
    while True:
        cand=( (len(r),len(tab[g]),r,g) for r in rows if len(r)<=12 for g,c in Counter(map(abs,r)).items() if c==1)
        item=min(cand,default=None)
        if not item:break
        _,_,r,g=item;longest=max(longest,len(r)); i=next(i for i,s in enumerate(r) if abs(s)==g);rep=r[i+1:]+r[:i]
        if r[i]>0:rep=inv(rep)
        subst={g:rep,-g:inv(rep)}; batch=tab[g].copy(); gens.remove(g)
        for w in batch:
            rows.remove(w)
            for v in set(map(abs,w)):tab[v].remove(w)
        for w in batch:
            t=cyclic(sum((subst.get(v,(v,)) for v in w),()))
            if t and t not in rows:
                rows.add(t)
                for v in set(map(abs,t)):tab[v].add(t)
    v={j:i+1 for i,j in enumerate(sorted(gens))}; words=sorted((cyclic(tuple((1 if j>0 else -1)*v[abs(j)] for j in w)) for w in rows),key=lambda w:(len(w),w))
    print('final',len(v),len(words),'max defining relator length',longest, 'length histogram',Counter(map(len,words))); return v,words
if __name__=='__main__':
    import sys
    gs,ws=simplify(sys.argv[1]); print('original Schreier generators',gs);print(*ws,sep='\n')
