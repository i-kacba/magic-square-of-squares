"""Generate the small four-chart Runge certificates in the original (x,y) phase coordinates."""
from itertools import product
from math import lcm
import argparse

from sympy import Poly, cancel, expand, factor, symbols
from EFERungeAC import model, x, y
from EFERungeACCharts import terms

# Coefficients of one member of each reciprocal pair. The last sign is the
# parity of H under simultaneous inversion of both coordinates.
seeds = {
    ('A',(1,1,1)): (1,{(0,1):5,(1,0):-6,(2,-1):8,(2,1):4,(3,0):-4,(4,-1):2,(4,1):2}),
    ('A',(1,1,-1)): (-1,{(0,1):-3,(1,0):2,(2,-1):8,(2,1):4,(3,0):4,(4,-1):2,(4,1):2}),
    ('C',(-1,1,1)): (1,{(1,0):1,(2,-1):-1,(2,1):2}),
    ('C',(-1,-1,-1)): (1,{(1,0):-1,(2,-1):1,(2,1):2})
}

def raw(kind, signs):
    s,t,v=signs
    powers=[(0,0),(0,2),(3,1),(4,2)] if kind=='A' else [(0,0),(4,2),(1,1),(4,0)]
    def parts(words):
        a,b,c,d=words
        return (a+s*b-t*c,a-s*b-v*d)
    S,T=parts([x**i*y**j for i,j in powers])
    U,V=parts([x**(4-i)*y**(2-j) for i,j in powers])
    return expand(U*T-S*V)

def transport(data,u,w):
    phases={((u*i+w*j)%2) for i,j in data}
    if len(phases)!=1:
        return None
    h=phases.pop()
    return {(i,j):int(c)*(-1)**(((u*i+w*j-h)%4)//2) for (i,j),c in data.items()}

def seed_for(kind,signs,F):
    target=terms(F)
    for (name,ss),(sym,half) in seeds.items():
        if name!=kind:
            continue
        base=terms(model(kind,*ss).as_expr())
        source=dict(half)
        source.update({(-i,-j):sym*c for (i,j),c in half.items()})
        for u,w in product(range(4),repeat=2):
            changed=transport(base,u,w)
            if changed not in (target,{k:-c for k,c in target.items()}):
                continue
            h=transport(source,u,w)
            if h is not None:
                return ss,u,w,sum(c*x**i*y**j for (i,j),c in h.items())
    raise ValueError((kind,signs))

def remove(F,H,axis,side):
    var=(x,y)[axis]
    opposite=side==-1
    flip=lambda expr: expand(expr.subs(var,1/var)) if opposite else expr
    f=flip(F)
    R=flip(H)
    Q=0
    degree=max(ij[axis] for ij in terms(f))
    for k in range(max(ij[axis] for ij in terms(R)),0,-1):
        q=cancel(R.coeff(var,k)/f.coeff(var,degree))*var**(k-degree)
        terms(q)
        R=expand(R-q*f)
        Q=expand(Q+q)
    assert max(ij[axis] for ij in terms(R))<=0
    assert expand(flip(H)-R-f*Q)==0
    return flip(R),flip(Q)

def lean_terms(expr):
    data=terms(expr)
    assert all(v==int(v) for v in data.values())
    return '['+', '.join(f'({i},{j},{int(c)})' for (i,j),c in sorted(data.items()))+']'

def signed_words(kind,rev):
    exps=[(0,0),(0,2),(3,1),(4,2)] if kind=='A' else [(0,0),(4,2),(1,1),(4,0)]
    if rev:
        exps=[(4-i,2-j) for i,j in exps]
    words=[f'(x^{i}*y^{j})' for i,j in exps]
    a,b,c,d=words
    return (f'({a} + signed s {b} - signed t {c})',f'({a} - signed s {b} - signed v {d})')

def bool_word(v):
    return 'true' if v else 'false'

def output():
    cases=[]
    for kind in ['A','C']:
        for ss in product((1,-1),repeat=3):
            F=model(kind,*ss).as_expr()
            ratio=factor(cancel(raw(kind,ss)/F))
            if ratio in (-1,-x*y-1,1-x*y):
                ratio,F=-ratio,-F
            assert ratio in (1,x*y+1,x*y-1),(kind,ss,ratio)
            axis='none' if ratio==1 else ('plus' if ratio==x*y+1 else 'minus')
            orig,u,w,H=seed_for(kind,ss,F)
            # Negative exponents are removed for the positive chart and conversely.
            pairs=[remove(F,H,ax,d) for ax,d in [(0,-1),(0,1),(1,-1),(1,1)]]
            scale=lcm(*(int(k.q) for R,Q in pairs for expr in (R,Q) for k in terms(expr).values()))
            h=expand(scale*H)
            bound=sum(abs(int(k)) for k in terms(h).values())
            head=' | '+', '.join(bool_word(b) for b in (kind=='C',*(s==-1 for s in ss)))
            cases.append((head,axis,lean_terms(F),lean_terms(h),[lean_terms(-scale*Q) for R,Q in pairs],bound))
            print(kind,ss,'base',orig,'twist',u,w,'scale',scale,'mass',bound,flush=True)
    b=['import EFERungeBDExplicit','','namespace ThreePrimeResidual.EFERungeAC','open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers EFERungeBD','',
       'inductive Factor where | none | plus | minus','',
       'def boundary : Bool → Bool → Bool → Bool → Factor']
    b += [head+' => .'+ax for head,ax,*_ in cases]
    b+=['','def curve : Bool → Bool → Bool → Bool → Terms']+[c[0]+' => '+c[2] for c in cases]
    b+=['','def small : Bool → Bool → Bool → Bool → Terms']+[c[0]+' => '+c[3] for c in cases]
    b+=['','def correction : Bool → Bool → Bool → Bool → Chart → Terms']
    for head,ax,F,h,qs,mass in cases:
        for j,q in zip(['xPositive','xNegative','yPositive','yNegative'],qs):
            b.append(head+', .'+j+' => '+q)
    b+=['','def limit : Bool → Bool → Bool → Bool → ℕ']+[c[0]+' => '+str(c[5]) for c in cases]
    b+=['','def removed {K : Type*} [Field K] (x y : K) : Factor → K',
        ' | .none => 1',' | .plus => x*y+1',' | .minus => x*y-1','',
        'def rawEquation {K : Type*} [Field K] (d s t v : Bool) (x y : K) : K :=','  if d then']
    for kind in ['C','A']:
        a,b0=signed_words(kind,False)
        c,d=signed_words(kind,True)
        b.append(f'    {c}*{b0} - {a}*{d}')
        if kind=='C': b.append('  else')
    b+=['','theorem raw_eq {K : Type*} [Field K] (d s t v : Bool) (x y : K) :',
        '    equation (if d then .C else .A) x y s t v = rawEquation d s t v x y := by',
        '  cases d <;> rfl','',
        'set_option maxHeartbeats 1500000 in',
        'theorem factorization {K : Type*} [Field K] (d s t v : Bool) (x y : K) :',
        '    equation (if d then .C else .A) x y s t v =',
        '        removed x y (boundary d s t v) * eval x y (curve d s t v) := by',
        '  rw [raw_eq]','  cases d <;> cases s <;> cases t <;> cases v <;>',
        '    norm_num [rawEquation,signed,removed,boundary,eval,termEval,curve] <;> ring','',
        'def charts (d s t v : Bool) (j : Chart) : Terms :=',
        '  normalize (small d s t v ++ multiply (curve d s t v) (correction d s t v j))','',
        'set_option maxRecDepth 8192 in','set_option maxHeartbeats 1500000 in',
        'theorem support (d s t v : Bool) (j : Chart) : ∀ m ∈ charts d s t v j, allowed j m := by',
        '  cases d <;> cases s <;> cases t <;> cases v <;> cases j <;> decide +kernel','',
        'theorem mass_exact (d s t v : Bool) : mass (small d s t v) = limit d s t v := by',
        '  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel','',
        '#print axioms factorization','#print axioms support','#print axioms mass_exact',
        'end ThreePrimeResidual.EFERungeAC','']
    return '\n'.join(b)

if __name__=='__main__':
    source=output()
    print('BEGIN_LEAN')
    print(source,end='')
