"""Check integral-coordinate cancellation and the interval proof on primitive conics."""
from fractions import Fraction as F
from math import gcd,isqrt,log
def double(x,d,k):
    n,b=x.numerator,x.denominator
    top=(n*n-d**4*b*b)**2+4*d**4*(n-k*k*b)**2*b*b
    bot=4*b*(n*n-d**4*b*b)*(n-k*k*b)
    assert bot!=0
    return F(top,bot),gcd(top,bot)
def check(d,c,k):
    u=1-F(c*c,d*d); P=F(0); Q=u*d*d
    R=[F(d**3*(3*d+s*2*c),(d+s*c)**2) for s in (-1,1)]
    pairs=[double(x,d,k) for x in [P,Q]+R]
    assert [g for x,g in pairs]==[d**4,1,d**4,d**4]
    for x,_ in pairs:
        for _ in range(2):
            x,g=double(x,d,k); assert g==1
    lo=(4*log(d)+log(5)-(log(4)+2*log(d))/3)/8
    hi=log(5)/8+(log(20)+2*log(d))/24
    assert lo>hi
if __name__=='__main__':
    count=0
    for d in range(2,450):
        for c in range(1,d):
            if gcd(c,d)>1:continue
            k=isqrt(2*d*d-c*c)
            if k*k+c*c==2*d*d:check(d,c,k);count+=1
    print(count,'admissible conics checked')
