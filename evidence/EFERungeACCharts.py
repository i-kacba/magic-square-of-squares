"""Exact integral Laurent identities at all four disjoint-support charts for A/C."""
from math import lcm
import sys
from sympy import Poly, cancel, expand, symbols

from EFERungeAC import flipped, model, x, y

# These basis vectors come from the first nonconstant space found in EFERungeAC.py.
functions = [
 ('A',(1,1,1),712*x**5*y**2+712*x**5+704*x**4*y**3-720*x**4*y-176*x**3*y**2-192*x**3-312*x**2*y+4*x*y**2+428*x+352*y**3+81*y),
 ('A',(1,1,-1),712*x**5*y**2+712*x**5-832*x**4*y**3+592*x**4*y-208*x**3*y**2+32*x**3-408*x**2*y+60*x*y**2-844*x+416*y**3+209*y),
 ('C',(-1,1,1),2*x**5*y**2-4*x**5-5*x**4*y**3+8*x**4*y-5*x**3*y**2+16*x**3+12*x**2*y-9*x*y**2+52*x+10*y**3+13*y),
 ('C',(-1,-1,-1),2*x**5*y**2+4*x**5+x**4*y**3+x**3*y**2+5*x*y**2+8*x+2*y**3-9*y)
]
def terms(h):
    out={}
    for t in expand(h).as_ordered_terms():
        if not t:
            continue
        d=t.as_powers_dict()
        a,b=int(d[x]),int(d[y])
        c=t/(x**a*y**b)
        assert c.is_Rational
        out[a,b]=c
    return out

def chart(F,H,axis):
    result,quot=H,0
    var=(x,y)[axis]
    degree=F.degree(var)
    head=F.as_expr().coeff(var,degree)
    for k in range(Poly(H,x,y).degree(var),0,-1):
        q=cancel(result.coeff(var,k)/head)*var**(k-degree)
        terms(q)
        result=expand(result-q*F.as_expr())
        quot=expand(quot+q)
    assert all(t[axis]<=0 for t in terms(result))
    assert expand(H-result-quot*F.as_expr())==0
    return result,quot

def leanpoly(data, shift=(0,0)):
    words=[]
    for (i,j),k in sorted(data.items()):
        assert k==int(k)
        active=[(v,e) for v,e in zip(('x','y'),(i+shift[0],j+shift[1])) if e]
        assert all(e>0 for v,e in active)
        word='*'.join(v if e==1 else f'{v}^{e}' for v,e in active)
        n=abs(int(k))
        if n!=1 or not word: word=str(n)+('*'+word if word else '')
        words.append(('+' if k>0 else '-')+word)
    return ''.join(words).lstrip('+') or '0'

def certificate():
    body=['import EFEPhaseTorus','','/-! Exact identities clearing the finite boundary poles of four A/C functions. -/',
          'namespace ThreePrimeResidual.EFERunge.AC','','section','variable {R : Type*} [CommRing R]','']
    for i,(kind,sign,H) in enumerate(functions):
        tag=kind+''.join('p' if s==1 else 'm' for s in sign)
        F=flipped(model(kind,*sign),True)
        A,Q=chart(F,H,0)
        B,T=chart(F,H,1)
        scale=lcm(*(int(k.q) for f in (H,A,B,Q,T) for k in terms(f).values()))
        form,altx,alty,qx,qy=[terms(scale*f) for f in (H,A,B,Q,T)]
        bound=sum(abs(int(k)) for k in form.values())
        print(kind,sign,'scale',scale,'absolute bound',bound,flush=True)
        body += [f'def curve{tag} (x y : R) := '+leanpoly(terms(F.as_expr())),
                 f'def h{tag} (x y : R) := '+leanpoly(form)]
        for label,rep,quot in [('X',altx,qx),('Y',alty,qy)]:
            a,b=(max(0,-min(e[k] for e in set(rep)|set(quot))) for k in (0,1))
            body += [f'def chart{label}{tag} (x y : R) := '+leanpoly(rep,(a,b)),
                     f'theorem identity{label}{tag} (x y : R) :',
                     f'    x^{a}*y^{b}*h{tag} x y = chart{label}{tag} x y +',
                     f'      ({leanpoly(quot,(a,b))})*curve{tag} x y := by',
                     f'  unfold h{tag} chart{label}{tag} curve{tag}', '  ring',
                     f'#print axioms identity{label}{tag}']
        body += ['']
    return '\n'.join(body+['end','end ThreePrimeResidual.EFERunge.AC',''])

if __name__=='__main__':
    source=certificate()
    if '--emit' in sys.argv:
        print('BEGIN_LEAN')
        print(source,end='')
