"""Split reflection-symmetric characters, certify distinct generic isogeny classes."""
from census import *
from fractions import Fraction as Q
from pathlib import Path

def roots(fam,s):
    ls=factors(fam)
    return [(-a*b,-a*c) for a,b,c in (ls[i] for i in s)]

def center(fam,s):
    pts=roots(fam,s); c=tuple(Q(sum(p[i] for p in pts),len(pts)) for i in range(2))
    if set(pts)=={tuple(2*a-b for a,b in zip(c,p)) for p in pts}: return c

def affine(fam,s,ref):
    a,b=roots(fam,s), roots(fam,ref)
    lead=prod(factors(fam)[i][0] for i in ref+s)
    from itertools import permutations
    for q,r in permutations(b,2):
        d=[v-w for v,w in zip(a[1],a[0])]; e=[v-w for v,w in zip(r,q)]
        k=next(Q(y,x) for x,y in zip(d,e) if x)
        if not k: continue
        h=tuple(y-k*x for x,y in zip(a[0],q))
        if {tuple(k*x+y for x,y in zip(p,h)) for p in a}!=set(b): continue
        sq=lead*k**len(s)
        if sq>0 and all(isqrt(x)**2==x for x in (sq.numerator,sq.denominator)): return k,h,sq
    return None

def evalq(x,z,p):
    f=Q(x[0])*z+x[1]; return f.numerator*pow(f.denominator,-1,p)%p

def character_poly(p,roots,lead):
    g=(len(roots)-1)//2; bl={}
    for d in range(1,g+1):
        ps=places(p,d); vals=np.full(len(ps),char(p,lead)**d); leg=np.array([char(p,i) for i in range(p)])
        for x in roots:
            ev=(x**d+sum(ps[:,i]*x**(d-1-i) for i in range(d)))*(-1)**d
            vals*=leg[ev%p]
        bl[d]=(int(vals.sum()),int((vals!=0).sum()))
    inf=0 if len(roots)%2 else char(p,lead)
    sums=tuple(-sum(d*bl[d][int((k//d)%2==0)] for d in range(1,k+1) if k%d==0)-inf**k for k in range(1,g+1))
    return frob(p,sums)

def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return tuple(out)

def run(fam):
    data=gather(fam); sigs=defaultdict(list); bytag={}; sources={}
    for s in subsets(fam):
        c=center(fam,s) if len(s)>=6 else None
        orig=tuple(v[s] for _,_,v in data); sources[tag(s)]=s
        if c is None: sigs[orig].append(tag(s));bytag[tag(s)]=orig;continue
        ps=roots(fam,s); lead=prod(factors(fam)[i][0] for i in s)
        pos=sorted({min((x-c[0],y-c[1]),(c[0]-x,c[1]-y)) for x,y in ps})
        vs=[[],[]]
        for (p,z,_),old in zip(data,orig):
            rr=[evalq(x,z,p)**2%p for x in pos]; A=character_poly(p,rr,lead); B=character_poly(p,[0]+rr,lead)
            assert multiply(A,B)==old; vs[0].append(A);vs[1].append(B)
        for sign,seq in zip('+-',vs): sigs[tuple(seq)].append(tag(s)+sign);bytag[tag(s)+sign]=tuple(seq)
    res=[]
    for sig,pieces in sigs.items():
        g=(len(sig[0])-1)//2; simple=(g==1 or any(not ell_divs(p,v) for (p,_,_),v in zip(data,sig)))
        assert simple,(g,pieces)
        refs=pieces[0]
        for key in pieces:
            if key[-1] in '+-':
                assert refs[-1]==key[-1]
                # An affine equivalence sends the barycentre to the barycentre,
                # intertwines both involutions, and descends to each signed quotient.
                assert affine(fam,sources[key[:-1]],sources[refs[:-1]])
            else:
                assert affine(fam,sources[key],sources[refs]),(key,refs)
        res.append((g,len(pieces),pieces))
    for g,n,ls in res: print(g,n,' '.join(ls))
    print('# signature multiplicities',sorted((g,n,sum(1 for a,b,c in res if a==g and b==n)) for g,n in set((a,b) for a,b,c in res)))
    return res,data

if __name__=='__main__':
    import sys
    run(sys.argv[1])
