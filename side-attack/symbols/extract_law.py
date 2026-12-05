#!/usr/bin/env python3
"""Find short explicit reciprocity laws for a type vector (generators: consts, roots, rho)."""
import sys, random, math, itertools
import hilbert_laws2 as H
from hilbert_laws import Span, row_from_bilinear, row_dyadic, row_real, val_unit

tstr = sys.argv[1]
per_prime = int(sys.argv[2]) if len(sys.argv) > 2 else 300
tbits = tuple(int(c) for c in tstr)
CN = {(-1,-1):"B",(-1,0):"c1",(-1,1):"D",(0,-1):"c2",(0,0):"e",(0,1):"c3",(1,-1):"F",(1,0):"c4",(1,1):"H"}
keep = [0,1,2] + list(range(3,12)) + list(range(12+2*len(H.PAIRS), H.NGEN))
names = ["-1","2","3"] + [CN[c] for c in H.CELLS] + [f"r{k}" for k in range(8)]
n = len(keep)
pairs = [(f,g) for f in range(n) for g in range(f+1,n)]
upper = [((1 << n) - 1) ^ ((1 << (f + 1)) - 1) for f in range(n)]
def bit(f,g): return f*n+g
def odd_row(vals,p,prec):
    A=X=0
    for k,gi in enumerate(keep):
        vu=val_unit(vals[gi],p,prec)
        if vu is None: return None
        v,u=vu
        if v&1: A|=1<<k
        if pow(u%p,(p-1)//2,p)!=1: X|=1<<k
    return row_from_bilinear(n,A,X,p%4==3,upper)
def dy_row(vals,prec):
    A=E=O=0
    for k,gi in enumerate(keep):
        y=vals[gi]%(1<<prec)
        if y==0: return None
        v=(y&-y).bit_length()-1
        if v>prec-8: return None
        u=(y>>v)%8
        if v&1: A|=1<<k
        if u in(3,7): E|=1<<k
        if u in(3,5): O|=1<<k
    return row_dyadic(n,A,E,O,upper)
rng=random.Random(11)
W=Span(); rowsW=[]
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]:
    for roots,rho,prec in H.odd_boards(p,per_prime,rng,tbits):
        row=odd_row(H.gen_values(roots,rho),p,prec)
        if row and W.add(row): rowsW.append(row)
basis=list(W.piv.values())
S2=[];S3=[];Sinf=[]
for roots,rho,tb,info,prec in H.dyadic_boards(per_prime,rng):
    if tb!=tbits: continue
    rho2=[(x if rng.random()<0.5 else -x) for x in rho]
    row=dy_row(H.gen_values(roots,rho2),prec)
    if row is not None: S2.append(row)
for roots,rho,info,prec in H.triadic_boards(max(60,per_prime//2),rng,tbits):
    rho2=[(x if rng.random()<0.5 else -x) for x in rho]
    row=odd_row(H.gen_values(roots,rho2),3,prec)
    if row is not None: S3.append(row)
for _ in range(500):
    u=rng.uniform(-1,1); v=rng.uniform(-1,1)
    if abs(u)+abs(v)>=1: continue
    roots={(i,j):math.sqrt(1+i*u+j*v) for (i,j) in H.CELLS}
    vals=H.gen_values(roots,[1.0]*8); NEG=0
    for k,gi in enumerate(keep):
        if vals[gi]<0: NEG|=1<<k
    Sinf.append(row_real(n,NEG,upper))
print(f"type {tstr}: rank W={len(basis)} of {len(pairs)}; samples 2:{len(S2)} 3:{len(S3)} inf:{len(Sinf)}")
# column signatures on the basis of W
col={}
for (f,g) in pairs:
    sig=0
    for k,b in enumerate(basis):
        if (b>>bit(f,g))&1: sig|=1<<k
    col[(f,g)]=sig
def evalset(c,S):
    vals=set()
    for h in S:
        s=0
        for (f,g) in c: s^=(h>>bit(f,g))&1
        vals.add(s)
    return vals
def show(c): return " * ".join(f"({names[f]},{names[g]})" for f,g in c)
laws=[]
zero=[pg for pg in pairs if col[pg]==0]
for pg in zero: laws.append((pg,))
bysig={}
for pg in pairs:
    if col[pg]: bysig.setdefault(col[pg],[]).append(pg)
for sig,lst in bysig.items():
    for a,b in itertools.combinations(lst,2): laws.append((a,b))
# triples
sigs=[(pg,col[pg]) for pg in pairs if col[pg]]
for (a,sa),(b,sb) in itertools.combinations(sigs,2):
    t=sa^sb
    if t in bysig:
        for c in bysig[t]:
            if c>b: laws.append((a,b,c))
print(f"laws of support <=3: {len(laws)}")
out=[]
for c in laws:
    v2,v3,vi=evalset(c,S2),evalset(c,S3),evalset(c,Sinf)
    const = len(v2)==1 and len(v3)==1 and len(vi)==1
    tot = (min(v2)^min(v3)^min(vi)) if const else None
    out.append((c,v2,v3,vi,tot))
contr=[o for o in out if o[4]==1]
nontriv=[o for o in out if o[4] is None]
print(f"constant laws with total 1 (contradictions): {len(contr)}")
for c,v2,v3,vi,tot in contr[:40]:
    print("  CONTRA:",show(c)," at2",sorted(v2),"at3",sorted(v3),"inf",sorted(vi))
print(f"laws with non-constant local value (shape constraints): {len(nontriv)}")
for c,v2,v3,vi,tot in nontriv[:40]:
    print("  SHAPE:",show(c)," at2",sorted(v2),"at3",sorted(v3),"inf",sorted(vi))
