"""Generate the prime-factor lists used by the Lean boundary sieve."""
from itertools import product
from sympy import factorint
from EFERungeBDExplicit import explicit


def test_p(d,s,t,v,w):
    if d:
        k=((2-v)*(96-64*s*v-v)-1)//2
        return 2*s*v*w*w+k*k
    return (w-44*t*v)**2+(484 if s==1 else -64)


def test_r(d,s,t,v,w):
    if d:
        a=16*(2-v)
        E=a-s*a*v//2+7*s*v
        G=-s*a+7*a*v//2+v-4
        return (w*w+2*s*E*G)**2+s*(E*E-s*G*G)**2
    A=4*w-60*t*v
    B=v*(140-3*s)
    C=8*s*t*v*(21+12*s)
    return 4*A**3-2*s*t*B**3-C**3-6*s*t*A*B*C


if __name__ == '__main__':
    for d,s,t,v in product((False,True),(1,-1),(1,-1),(1,-1)):
        _,H,_,_=explicit(d,s,t,v)
        mass=sum(abs(c) for c in H.values())
        center=sum(H.values())
        print('D' if d else 'B',s,t,v,mass,center,flush=True)
        for j in range(-24,25):
            w=center+64*j
            if abs(w)>mass:
                continue
            n=test_p(d,s,t,v,w)
            assert n
            p=factorint(abs(n))
            print('p',j,w,n,p,flush=True)
            if any(k%4==1 and e>=2 for k,e in p.items()):
                nr=test_r(d,s,t,v,w)
                assert nr
                R=factorint(abs(nr))
                print('r',j,w,nr,R,flush=True)
                assert all(k%4!=1 or e<2 for k,e in R.items())
