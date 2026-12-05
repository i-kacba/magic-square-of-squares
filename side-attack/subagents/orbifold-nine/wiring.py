"""Projective arrangements in coordinates (m,a,b), deconed by m=0."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
def inv(w): return tuple(-i for i in w[::-1])
def reduce(w,orb=False,cyclic=False):
    s=[]
    for a in w:
        if orb: a=abs(a)
        if s and s[-1]==(a if orb else -a): s.pop()
        else: s.append(a)
    if cyclic:
        while len(s)>1 and s[0]==(s[-1] if orb else -s[-1]): s=s[1:-1]
    return tuple(s)
def grid(extra=False):
    l=[(1,i,j) for i in (-1,0,1) for j in (-1,0,1) if i or j]
    if extra: l.extend([(0,1,0),(0,0,1),(0,1,1),(0,1,-1)])
    return l
def wiring(lines,orb=True,t=F(19,7)):
    # x=a+t*b, y=b
    formula=[(F(-i,j-i*t),F(-m,j-i*t)) for m,i,j in lines]
    events={}
    for i,j in combinations(range(len(lines)),2):
        u,v=formula[i]; U,V=formula[j]
        if u!=U:
            x=(V-v)/(u-U); events.setdefault((x,u*x+v),set()).update((i,j))
    left=sorted(range(len(lines)),key=lambda i:(-formula[i][0],formula[i][1]))
    order=left[:]; g=[(j+1,) for j in order]; relations=[]; moves=[]
    for p,s in sorted(events.items()):
        k=min(order.index(i) for i in s); r=len(s); h=g[k:k+r]; P=sum(h,())
        assert set(order[k:k+r])==s
        moves.append((k+1,r))
        # last commutation follows from the preceding r-1.
        for a in h[:-1]: relations.append(reduce(P+a+inv(P)+inv(a),orb,True))
        new=[]
        for i in reversed(range(r)):
            pre=sum(h[:i],()); post=sum(h[i+1:],())
            w=min((reduce(pre+h[i]+inv(pre),orb),reduce(inv(post)+h[i]+post,orb)),key=len)
            new.append(w)
        g[k:k+r]=new; order[k:k+r]=reversed(order[k:k+r])
    if orb:
        P=tuple(j+1 for j in left); relations.append(P*2)
        relations.extend([(i+1,)*2 for i in range(len(lines))])
    return left,moves,relations
def inputs():
    return dict(nine=grid(),thirteen=grid(True),generic=[(k*k,k,1) for k in (1,2,3,4)],quadrilateral=[(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,-1)])
def write_presentation(path,n,rel):
    header=f"{n} {len(rel)}\n"
    path.write_text(header+"".join(" ".join(map(str,r))+" 0\n" for r in rel))

if __name__=='__main__':
    for name,l in inputs().items():
        left,moves,rel=wiring(l)
        print(name,'left (one-based)',[i+1 for i in left],'moves',moves)
        write_presentation(Path(__file__).with_name(name+'.pres'),len(l),rel)
        if name in ('nine','thirteen'):
            write_presentation(Path(__file__).with_name(name+'-complement.pres'),len(l),wiring(l,orb=False)[2])
