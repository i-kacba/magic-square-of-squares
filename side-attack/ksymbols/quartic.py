"""Quartic Hilbert symbols over Q(i), encoded in two integer bit planes."""
from functools import lru_cache

from fields import Field, I, PrecisionError, prime_factors, tame_places, upper, val_unit


def add(a,b):
    return a[0]^b[0], a[1]^b[1]^(a[0]&b[0])


def mul(c,a):
    if c==1:
        return a
    if c==2:
        return 0,a[0]
    if c==3:
        return a[0],a[1]^a[0]
    return (0,0)


def make_masks(coords):
    masks=[(0,0) for _ in coords[0]]
    for j,c in enumerate(coords):
        for k,b in enumerate(c):
            lo,hi=masks[k]
            masks[k]=(lo|((b&1)<<j),hi|((b>>1)<<j))
    return masks


def row(coords, partner, nr):
    n=len(coords)
    mask=upper(n,nr)
    basis=make_masks(coords)
    low=high=0
    for j,c in enumerate(coords):
        value=(0,0)
        for k,b in enumerate(partner(c)):
            if b:
                value=add(value,mul(b,basis[k]))
        low|=(value[0]&mask[j])<<(j*n)
        high|=(value[1]&mask[j])<<(j*n)
    return low,high


def gaussian_power(a,b,e,p):
    x,y=1,0
    while e:
        if e&1:
            x,y=(x*a-y*b)%p,(x*b+y*a)%p
        a,b=(a*a-b*b)%p,2*a*b%p
        e>>=1
    return x,y


def tame_coordinates(vals,p,k,pr=None):
    P=p**k
    sq=None if pr is None else pr.sqrt
    for ca,cb,_,_ in tame_places(I,p,k,sq):
        out=[]
        if cb is None:
            i=ca[1]
            powers={1:0,i%p:1,p-1:2,-i%p:3}
            e=(p-1)//4
            for a,b in vals:
                v,u=val_unit((a+b*i)%P,p)
                out.append((v&3,powers[pow(u%p,e,p)]))
        else:
            e=(p*p-1)//4
            powers={(1,0):0,(0,1):1,(p-1,0):2,(0,p-1):3}
            for a,b in vals:
                a,b=a%P,b%P
                if not (a or b):
                    raise PrecisionError
                v=min(val_unit(a,p)[0] if a else k,val_unit(b,p)[0] if b else k)
                pp=p**v
                u,w=a//pp%p,b//pp%p
                q=0 if w==0 else powers[gaussian_power(u,w,e,p)]
                out.append((v&3,q))
        yield out,2*(e&1)


def tame(vals,p,k,nr,pr=None):
    result=(0,0)
    for coords,sgn in tame_coordinates(vals,p,k,pr):
        if any(a for a,_ in coords):
            result=add(result,row(coords,lambda c:((sgn*c[0]-c[1])&3,c[0]),nr))
    return result


class Wild:
    def __init__(self):
        # v_pi(4)=4. Hensel makes 1+pi^9 O a subgroup of fourth powers.
        self.ring=Field(2,-1,I.pi,I.div_num)
        self.ring.m=9
        digits=self.ring.digits
        times=I.mul
        powers=[I.one]
        for _ in range(8):
            powers.append(times(powers[-1],I.pi))
        units=[tuple(sum(powers[i][j]*((u>>i)&1) for i in range(9)) for j in range(2))
               for u in range(1,1<<9,2)]
        fourth=[times(times(u,u),times(u,u)) for u in units]
        covered={digits(u):u for u in fourth}
        classes={u:(0,0,0,0) for u in covered}
        reps=[I.pi]
        for u in sorted(units,key=lambda a:(I.norm(a),sum(map(abs,a)))):
            if digits(times(u,u)) in covered:
                continue
            j=len(reps)
            for x,a in list(covered.items()):
                for v in range(1,4):
                    a=times(a,u)
                    y=digits(a)
                    assert y not in covered
                    covered[y]=a
                    classes[y]=classes[x][:j]+(v,)+classes[x][j+1:]
            reps.append(u)
        assert len(covered)==256 and len(reps)==4
        self.classes=classes
        self.two=self.primitive_class(I.div_pi(I.div_pi((2,0))))
        self.two=(2,*self.two[1:])
        primes=sorted(set(p for u in reps for p in prime_factors(I.norm(u)))-{2})
        mat=[[0]*4 for _ in reps]
        for p in primes:
            k=1+max(val_unit(I.norm(a),p)[0] for a in reps)
            for coords,sgn in tame_coordinates(reps,p,k):
                for i,(a,x) in enumerate(coords):
                    for j,(b,y) in enumerate(coords):
                        mat[i][j]=(mat[i][j]-(a*y-b*x+sgn*a*b))&3
        self.mat=mat

    @lru_cache(maxsize=2048)
    def primitive_class(self,a):
        v=0
        while not I.digit(a):
            a=I.div_pi(a)
            v+=1
        return (v&3,*self.classes[self.ring.digits(a)][1:])

    def classify(self,a,k):
        a,b=(x%(1<<k) for x in a)
        u=a|b
        if not u:
            raise PrecisionError
        v=(u&-u).bit_length()-1
        if k-v<5:
            raise PrecisionError
        c=self.primitive_class(((a>>v)&31,(b>>v)&31))
        return tuple((w+v*x)&3 for w,x in zip(c,self.two))

    @lru_cache(maxsize=256)
    def partner(self,c):
        return tuple(sum(c[j]*self.mat[j][k] for j in range(4))&3 for k in range(4))


@lru_cache(maxsize=1)
def wild():
    return Wild()


def symbol_row(vals,p,k,nr=0,pr=None):
    if p==0:
        return 0,0
    if p==2:
        W=wild()
        return row([W.classify(a,k) for a in vals],W.partner,nr)
    return tame(vals,p,k,nr,pr)


def coefficient(row,j):
    return ((row[0]>>j)&1)|(((row[1]>>j)&1)<<1)


class Howell:
    """Echelon form over Z/4, also adding 2r for every leading-2 row r."""
    def __init__(self):
        self.piv={}
        self.pivot_mask=0

    def add(self,r):
        while bits:=r[0]|r[1]:
            j=bits.bit_length()-1
            c=coefficient(r,j)
            if j in self.piv:
                d,a=self.piv[j]
                if d==2 and c&1:
                    if c==3:
                        r=mul(3,r)
                    self.piv[j]=(1,r)
                    r=add(a,mul(2,r))
                else:
                    r=add(r,mul((-(c//d))%4,a))
                continue
            if c==3:
                r=mul(3,r)
                c=1
            self.piv[j]=(c,r)
            self.pivot_mask|=1<<j
            if c==1:
                return
            r=mul(2,r)

    def nf(self,r):
        remaining=self.pivot_mask
        while bits:=(r[0]|r[1])&remaining:
            j=bits.bit_length()-1
            remaining^=1<<j
            d,a=self.piv[j]
            c=coefficient(r,j)
            if c>=d:
                r=add(r,mul((-(c//d))%4,a))
        return r

    def rank(self):
        from experiment import Span
        mod2=Span()
        logsize=0
        for d,(low,_) in self.piv.values():
            mod2.add(low)
            logsize+=2 if d==1 else 1
        u=mod2.rank()
        return u,logsize-2*u
