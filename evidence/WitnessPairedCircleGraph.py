
"""Graphs between the two corner circles of a centered magic board."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm
import sys
from sympy import Matrix, Poly, Symbol, QQ

X=Symbol("x")
DIR=((1,1),(1,-1),(-1,1),(-1,-1))
LINES=((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
FIXED_PARAMETERS=tuple(map(Q,("1/6","1/7","1/8","1/9","1/10","1/12","1/14","1/17","1/20","1/24","1/32","2/17","2/19","3/23","3/29")))
EXCLUDED={Q(24,25),Q(5544,7225),Q(2184,7225),Q(120,169)}
SYM=((1,0,0,1),(1,1,-1,1),(0,-1,1,0),(1,-1,1,1),
     (-1,0,0,1),(-1,1,1,1),(0,1,1,0),(-1,-1,-1,1))


def square(x):
    x=Q(x)
    if x<0:
        return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return Q(a,b) if a*a==x.numerator and b*b==x.denominator else None


def offset(p,q):
    return Q(4*p*q*(q*q-p*p),(p*p+q*q)**2)


def off(t):
    return offset(t.numerator,t.denominator)


def circle(d):
    r,s=square(1+d),square(1-d)
    if r is None or s is None:
        return None
    t=(r-s)/(2+r+s)
    assert off(t)==d
    return t


def grid(a,b):
    return (1+a,1-a-b,1+b,1-a+b,Q(1),1+a-b,1-b,1+a+b,1-a)


def shape(a,b):
    return tuple(sorted((abs(a),abs(b))))


def good(a,b):
    return abs(a)+abs(b)<1 and len(set(grid(a,b)))==9


def edges(a,b):
    return tuple(1+s*a+r*b for s,r in DIR)


def exact(t,u):
    a,b=off(t),off(u)
    if not good(a,b):
        return None
    hits=tuple(i for i,v in enumerate(edges(a,b)) if square(v) is not None)
    if hits:
        g=grid(a,b)
        assert all(sum(g[i] for i in line)==3 for line in LINES)
        if len(hits)==4:
            full(g,t,u)
    return hits


def full(g,t,u):
    roots=tuple(square(x) for x in g)
    assert all(roots)
    den=lcm(*(x.denominator for x in roots))
    ints=tuple(int(den*x) for x in roots)
    common=gcd(*ints)
    vals=tuple((x//common)**2 for x in ints)
    assert len(set(vals))==9 and all(sum(vals[i] for i in line)==3*vals[4] for line in LINES)
    print("FULL",t,u,vals,flush=True)
    raise SystemExit(90)


def poly(s):
    return Poly(s,X,domain=QQ)


def jet(f,t,n):
    r=square(Q(f.eval(t)))
    if r is None or not r:
        return None
    coeffs=[r]
    deriv=f
    factorial=1
    for j in range(1,n+1):
        deriv=deriv.diff()
        factorial*=j
        prev=sum(coeffs[i]*coeffs[j-i] for i in range(1,j))
        coeffs.append((Q(deriv.eval(t))/factorial-prev)/(2*r))
    return poly(sum(c*(X-t)**k for k,c in enumerate(coeffs)))


def osculate(f,t):
    y=jet(f,t,f.degree()//2)
    if y is None:
        return ()
    diff=f-y*y
    if diff.is_zero:
        return ()
    divisor=poly(X-t)
    while diff.eval(t)==0:
        diff=diff.exquo(divisor)
    return tuple(map(Q,diff.ground_roots()))


def anchor_rows():
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).with_name("witness")))
    import double_seed as old
    source_rows=[(old.BRE,"Bremner"),*old.catalogue()]
    anchors={}
    for (a,b),label in source_rows:
        candidates=[d for d in map(abs,(a,b,a+b,a-b)) if circle(d) is not None]
        for x,y in combinations(candidates,2):
            c,d=shape(x,y)
            if set((c,d))&EXCLUDED or not good(c,d):
                continue
            t,u=circle(c),circle(d)
            hits=exact(t,u)
            if hits:
                anchors[(t,u)]=(label,hits)
    catalogue=tuple(anchors)
    for t in FIXED_PARAMETERS:
        a=off(t)
        if a in EXCLUDED:
            continue
        for sign in (-1,1):
            f=poly((1+sign*a)*(1+X*X)**2+4*X*(1-X*X))
            for u in osculate(f,Q(0)):
                b=abs(off(u))
                c,d=shape(a,b)
                if set((c,d))&EXCLUDED or not good(c,d):
                    continue
                v,w=circle(c),circle(d)
                hits=exact(v,w)
                assert hits
                anchors.setdefault((v,w),("square-quartic tangent",hits))
    def key(pair):
        return max(max(abs(x.numerator),x.denominator) for x in pair),pair
    chosen=tuple(sorted(anchors,key=key)[:8])
    print("ANCHOR POOL",len(catalogue),"catalogue",len(anchors),"total",flush=True)
    for k,(t,u) in enumerate(chosen):
        print("ANCHOR",k,str(t),str(u),anchors[(t,u)],flush=True)
    return chosen,anchors


def canon(m):
    m=tuple(map(Q,m))
    den=lcm(*(z.denominator for z in m))
    ints=tuple(int(z*den) for z in m)
    g=gcd(*ints)
    g*=1 if next(z for z in ints if z)>0 else -1
    return tuple(z//g for z in ints)


def mm(m,n):
    a,b,c,d=m
    e,f,g,h=n
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def det(m):
    a,b,c,d=m
    return a*d-b*c


def inv(m):
    a,b,c,d=m
    return (d,-b,-c,a)


def graph_key(m):
    return min(canon(mm(mm(s,n),t)) for n in (m,inv(m)) for s in SYM for t in SYM)


def isometric(m):
    a,b,c,d=m
    return a*a+c*c==b*b+d*d and a*b+c*d==0


def affine_chart(m):
    return any(mm(mm(s,m),t)[2]==0 for s in SYM for t in SYM)


def incidence(t,u):
    return [t,1,-t*u,-u]


def from_rows(rows):
    ns=Matrix(rows).nullspace()
    if len(ns)!=1:
        return None
    m=canon(ns[0])
    return m if det(m) else None


def derivative(t):
    return 4*(1-6*t*t+t**4)/(1+t*t)**3


def graph_rows():
    chosen,all_anchors=anchor_rows()
    seen=set()
    sym_keys=tuple(map(canon,SYM))
    derived=Counter()
    def register(m,kind,ids):
        derived[kind+" proposed"]+=1
        if not m or m in sym_keys:
            derived[kind+" singular or symmetry"]+=1
            return
        if kind!="rotation" and (isometric(m) or affine_chart(m)):
            derived[kind+" prior type"]+=1
            return
        k=graph_key(m)
        if k not in seen:
            seen.add(k)
            derived[kind+" kept"]+=1
            graphs.append((m,kind,ids))
    graphs=[]
    for ids in combinations(range(len(chosen)),3):
        register(from_rows([incidence(*chosen[i]) for i in ids]),"three",ids)
    for i,(t,u) in enumerate(chosen):
        j=(i+1)%len(chosen)
        for edge in all_anchors[(t,u)][1]:
            s,r=DIR[edge]
            slope=-s*derivative(t)/(r*derivative(u))
            m=from_rows([incidence(t,u),incidence(*chosen[j]),[1,0,-u-slope*t,-slope]])
            register(m,"tangent",(i,j,edge))
        k=(u-t)/(1+t*u)
        register(canon((1,k,-k,1)),"rotation",(i,))
    print("GRAPH CENSUS",dict(derived),flush=True)
    for i,(m,kind,ids) in enumerate(graphs):
        print("GRAPH",i,m,kind,ids,flush=True)
    return graphs,tuple(all_anchors)


def edge_polys(m):
    a,b,c,d=m
    p,q=poly(a*X+b),poly(c*X+d)
    H=poly((1+X*X)**2)
    J=(p*p+q*q)**2
    N=poly(4*X*(1-X*X))
    B=4*p*q*(q*q-p*p)
    return tuple(H*J+s*N*J+r*B*H for s,r in DIR)


def reduced(f):
    scalar,parts=f.sqf_list()
    g=poly(scalar)
    for factor,exp in parts:
        if exp%2:
            g*=factor
    return g


def evaluate(m,p,q):
    a,b,c,d=m
    r,s=a*p+b*q,c*p+d*q
    A,B=offset(p,q),offset(r,s)
    if not good(A,B):
        return None
    g=grid(A,B)
    assert all(sum(g[i] for i in line)==3 for line in LINES)
    hits=tuple(i for i,z in enumerate(edges(A,B)) if square(z) is not None)
    if len(hits)==4:
        full(g,Q(p,q),Q(r,s))
    return A,B,hits


def scan(start,stop,limit):
    graphs,anchors=graph_rows()
    old={shape(off(t),off(u)) for t,u in anchors}
    stats=Counter()
    records=[]
    for index,(m,kind,ids) in enumerate(graphs[start:stop],start):
        fs=edge_polys(m)
        red=tuple(map(reduced,fs))
        ds=tuple(f.degree() for f in red)
        print("DEGREES",index,tuple(f.degree() for f in fs),ds,flush=True)
        ts={(p,q):"box" for q in range(1,limit+1) for p in range(-limit,limit+1) if gcd(p,q)==1}
        ts[(1,0)]="infinity"
        roots={Q(0),Q(1),Q(-1)}
        for t,u in anchors:
            a,b,c,d=m
            if (a*t+b)==u*(c*t+d):
                roots.add(t)
        for k,f in enumerate(red):
            for t in sorted(roots):
                for v in osculate(f,t):
                    ts[(v.numerator,v.denominator)]=("osculation",k,str(t))
        counts=Counter()
        for (p,q),origin in ts.items():
            ans=evaluate(m,p,q)
            if ans is None:
                counts["degenerate or nonpositive"]+=1
                continue
            a,b,hits=ans
            if shape(a,b) in old:
                counts["selected seed orbit"]+=1
                continue
            counts[len(hits)]+=1
            key=(-len(hits),max(abs(p),q),index)
            record=(key,index,m,p,q,str(a),str(b),hits,origin)
            records.append(record)
            if hits:
                print("HIT",record,flush=True)
        stats.update(counts)
        print("CASE",index,kind,"candidates",len(ts),"counts",dict(counts),flush=True)
    print("FINAL",start,stop,limit,dict(stats),"best",min(records) if records else None,flush=True)



def rotation_obstructions():
    from cypari2 import Pari
    pari=Pari()
    graphs,_=graph_rows()
    counts=Counter()
    for idx,(m,kind,_) in enumerate(graphs):
        if kind!="rotation":
            continue
        a,b,_,_=m
        k=Q(b,a)
        C,S=(1-k*k)/(1+k*k),2*k/(1+k*k)
        forms=((0,1),(1,-1),(1,-4*C*C),(1-4*S*S,4*S*S))
        seed=S*S
        for indices in combinations(range(4),3):
            selected=[forms[i] for i in indices]
            K=Q(1)
            for _,b in selected:
                K*=b
            offsets=[K*a/b for a,b in selected]
            if len(set(offsets))<3:
                counts["degenerate"]+=1
                continue
            D=lcm(*(z.denominator for z in offsets))
            b1,b2,b3=(int(z*D**2) for z in offsets)
            model=pari.ellinit([0,b1+b2+b3,0,b1*b2+b1*b3+b2*b3,b1*b2*b3])
            y=K*D**3
            for a,b in selected:
                y*=square(a+b*seed)
            marked=pari([str(K*D**2*seed),str(y)])
            assert pari.ellisoncurve(model,marked)
            order=int(pari.ellorder(model,marked))
            print("MARKED",idx,indices,(b1,b2,b3),"order",order,flush=True)
            if order==0:
                counts["positive rank"]+=1
                continue
            bounds=pari.ellrank(model,0)
            if int(bounds[1])!=0:
                counts["rank zero unconfirmed"]+=1
                continue
            torsion=pari.elltors(model)
            possibilities=set()
            for ns in product(*(range(int(d)) for d in torsion[1])):
                R=pari([0])
                for n,p in zip(ns,torsion[2]):
                    R=pari.elladd(model,R,pari.ellmul(model,p,n))
                if len(R)!=2:
                    continue
                x=Q(str(R[0]))/(K*D**2)
                if all(square(a+b*x) is not None for a,b in forms):
                    possibilities.add(x)
            proof=possibilities<={seed}
            counts["global obstruction" if proof else "extra torsion possibilities"]+=1
            print("RANK ZERO",idx,indices,"bounds",bounds,"torsion",torsion,
                  "possibilities",sorted(possibilities),"force AB zero",proof,flush=True)
    print("FINAL ROTATION OBSTRUCTIONS",dict(counts),flush=True)


def bitangencies(start,stop):
    from cypari2 import Pari
    pari=Pari()
    t=pari("x")
    lam=pari("y")
    anchors,_=anchor_rows()
    s,u=anchors[0]
    v,w=anchors[1]
    cv=lambda q: pari(str(q))
    U=cv(u)*(t-cv(v))-lam*cv(w)*(t-cv(s))
    V=(t-cv(v))-lam*(t-cv(s))
    H=(1+t*t)**2
    J=(U*U+V*V)**2
    A=4*t*(1-t*t)
    B=4*U*V*(V*V-U*U)
    for i,(a,b) in enumerate(DIR[start:stop],start):
        N=H*J+a*A*J+b*B*H
        discr=pari.poldisc(N,"x")
        assert discr
        factors=pari.factor(discr)
        deg=[(int(f.poldegree("y")),int(e)) for f,e in zip(factors[0],factors[1])]
        roots=[]
        for f in factors[0]:
            if int(f.poldegree("y"))==1:
                roots.append(Q(str(-f.polcoef(0,"y")/f.polcoef(1,"y"))))
        valid=[]
        for r in roots:
            if not r:
                continue
            m=canon((u-r*w,-u*v+r*w*s,1-r,-v+r*s))
            assert det(m)
            fs=edge_polys(m)
            valid.append((str(r),m,isometric(m),affine_chart(m),reduced(fs[i]).degree()))
        print("DISCRIMINANT",i,"degree",int(discr.poldegree("y")),"factors",deg,
              "rational",list(map(str,roots)),"valid",valid,flush=True)
    print("FINAL BITANGENCY",start,stop,flush=True)


def control():
    graphs,_=graph_rows()
    m=graphs[57][0]
    f=reduced(edge_polys(m)[3])
    y=jet(f,Q(1),2)
    diff=(f-y*y).exquo(poly((X-1)**3))
    r,=osculate(f,Q(1))
    print("CONTROL",m,"F",str(f.as_expr()),"jet",str(y.as_expr()),
          "residual",str(diff.as_expr()),"t",str(r),flush=True)
    print("CONTROL BOARD",evaluate(m,r.numerator,r.denominator),flush=True)

if __name__=="__main__":
    if len(sys.argv)==1:
        graph_rows()
    elif sys.argv[1]=="rotation":
        rotation_obstructions()
    elif sys.argv[1]=="bitangency":
        bitangencies(*map(int,sys.argv[2:]))
    elif sys.argv[1]=="control":
        control()
    else:
        scan(*map(int,sys.argv[1:]))
