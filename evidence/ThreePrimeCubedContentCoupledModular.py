"""Find common-sign residue witnesses without scanning board heights."""

from itertools import product
from math import gcd, isqrt

from ThreePrimeCubedContentCoupledCensus import COEFF, WIDTHS

OPEN = ["0020/0102/0221", "0020/0201/0221", "0020/0210/0212",
        "0020/0012/0201", "0020/0122/0201"]


def split_primes(limit):
    prime = [True] * (limit + 1)
    prime[:2] = [False, False]
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = [False] * (1 + (limit-p*p)//p)
    return [(x*x + y*y, x, y)
            for x in range(2, isqrt(limit) + 1)
            for y in range(1, min(x-1, isqrt(limit-x*x)) + 1)
            if prime[x*x + y*y]]


def shape(profile, at):
    m = profile[at].index(1)
    other = 3-at
    cols = []
    for j in range(4):
        if j == m:
            continue
        flip = profile[at][j] == 0
        e, h = ((WIDTHS[i] - profile[i][j]) if flip else profile[i][j]
                for i in (0, other))
        cols.append((j, flip, e, h, COEFF[m][j]))
    return cols


def equations(cols, signs, v, modulus):
    pivot, *tail = cols
    i, fi, ai, bi, ci = pivot
    for j, fj, aj, bj, cj in tail:
        k = signs[i]*signs[j]*(-1 if fi != fj else 1)
        rhs = k*cj*pow(ci,-1,modulus)*pow(v,2*(bi-bj),modulus) % modulus
        yield 2*(aj-ai),rhs


def compatibility(eqs, modulus):
    (a,x),(b,y) = eqs
    common = gcd(a,b)
    if not common:
        return x == y == 1
    return pow(x,b//common,modulus) == pow(y,a//common,modulus)


def roots(eqs, p):
    m = p*p
    a,x = next((a,x) for a,x in eqs if a)
    if a < 0:
        a,x = -a,pow(x,-1,m)
    for u in range(1,p):
        if pow(u,a,p) != x%p:
            continue
        derivative = a*pow(u,a-1,p) % p
        assert derivative
        k = (x-pow(u,a,m))//p * pow(derivative,-1,p) % p
        lifted = u+k*p
        if all(pow(lifted,e,m) == v for e,v in eqs):
            yield lifted


def local(active, other):
    p,x,y = active
    _,a,b = other
    m = p*p
    i = -(x*x-y*y)*pow(2*x*y,-1,m) % m
    # The chosen root kills the square of the active generator. Negate it
    # to make that generator the unit in every locally oriented word.
    i = -i % m
    v = (a+i*b)*pow(a-i*b,-1,m) % m
    return i,v


def crt(a, m, b, n):
    return a + ((b-a)*pow(m,-1,n) % n)*m


def check_offsets(profile, A, B, C, signs):
    def mul(z,w):
        return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]

    values = []
    for j in range(4):
        z = (1,0)
        for indices, width, (x,y) in zip(profile, WIDTHS, (A,B,C)):
            e = indices[j]
            for t in range(width):
                z = mul(z, (x,y if t < e else -y))
        values.append(signs[j]*2*z[0]*z[1])
    a,b,c,d = values
    return values, (c-a-b,d-a+b)


def gaussian_lift(i, u, p):
    modulus = p*p
    inv2 = pow(2,-1,modulus)
    return (u+1)*inv2 % modulus, (u-1)*inv2*pow(i,-1,modulus) % modulus


def find(label, primes):
    profile = tuple(tuple(map(int, row)) for row in label.split("/"))
    shapes = shape(profile,1), shape(profile,2)
    all_signs = [(1,*s) for s in product((1,-1),repeat=3)]
    for B in primes:
        q = B[0]
        for C in primes:
            r = C[0]
            if q == r:
                continue
            iq,vq = local(B,C)
            for signs in all_signs:
                qeq = tuple(equations(shapes[0],signs,vq,q*q))
                if not compatibility(qeq,q*q):
                    continue
                ir,vr = local(C,B)
                req = tuple(equations(shapes[1],signs,vr,r*r))
                if not compatibility(req,r*r):
                    continue
                for uq,ur in product(roots(qeq,q),roots(req,r)):
                    lq,lr = gaussian_lift(iq,uq,q),gaussian_lift(ir,ur,r)
                    A = tuple(crt(a,q*q,b,r*r) for a,b in zip(lq,lr))
                    values,errors = check_offsets(profile,A,B[1:],C[1:],signs)
                    assert all(e%(q*q*r*r) == 0 for e in errors)
                    return A,B,C,signs,values,errors


def local_model():
    """Solve both systems with all three local norm identities.

    The Gaussian integers reconstructed by CRT need only realize those
    identities in the two local rings.
    """
    label = "0020/0210/0212"
    profile = tuple(tuple(map(int, row)) for row in label.split("/"))
    shapes = shape(profile,1), shape(profile,2)

    def coordinates(u, v, i, m):
        return (u+v)*pow(2,-1,m)%m, (u-v)*pow(2*i,-1,m)%m

    def inactive_ratios(s, t, cols, signs):
        m = s*s
        # The double-power equation is linear after fixing the ratio of
        # the cubed generator to its conjugate to one.
        for residue in range(1,s):
            if not all(v == 1 for _,v in equations(cols,signs,residue,s)):
                continue
            v = next((v for v in range(residue,m,s)
                      if all(vv == 1 for _,vv in equations(cols,signs,v,m))), None)
            if v is not None:
                for a in range(1,s):
                    if (a*a-t*v)%s:
                        continue
                    a = a+s*((t*v-a*a)//s*pow(2*a,-1,s)%s)
                    yield a, a*pow(v,-1,m)%m
                    break

    primes = split_primes(512)
    for Q in primes:
        q = Q[0]
        mq = q*q
        for R in primes:
            r = R[0]
            if q >= r:
                continue
            mr = r*r
            iq,_ = local(Q,R)
            ir,_ = local(R,Q)
            for signs in [(1,1,a,b) for a,b in product((1,-1),repeat=2)]:
                qC = next(inactive_ratios(q,r,shapes[0],signs),None)
                if qC is None:
                    continue
                rB = next(inactive_ratios(r,q,shapes[1],signs),None)
                if rB is None:
                    continue
                def lift(a, b):
                    return tuple(crt(x,mq,y,mr) for x,y in zip(a,b))
                for P in primes:
                    p = P[0]
                    if p in (q,r):
                        continue
                    def p_root(s):
                        for a in range(1,s):
                            if (a*a-p)%s == 0:
                                return a+s*((p-a*a)//s*pow(2*a,-1,s)%s)
                    aq,ar = p_root(q),p_root(r)
                    if aq is None or ar is None:
                        continue
                    real, _ = lift((aq,0),(ar,0))
                    A = (real, mq*mr)
                    B = lift(coordinates(1,q,iq,mq),coordinates(*rB,ir,mr))
                    C = lift(coordinates(*qC,iq,mq),coordinates(1,r,ir,mr))
                    values,errors = check_offsets(profile,A,B,C,signs)
                    assert all(e%(mq*mr) == 0 and e != 0 for e in errors)
                    assert all((x*x+y*y-z)%(mq*mr) == 0
                               for (x,y),z in zip((A,B,C),(p,q,r)))
                    return label, (p,q,r), (A,B,C), signs, values, errors
    return None


if __name__ == "__main__":
    import sys
    if sys.argv[1] == "--local-model":
        print(local_model(),flush=True)
    else:
        primes = split_primes(int(sys.argv[1]))
        for label in OPEN:
            print(label, find(label, primes), flush=True)
