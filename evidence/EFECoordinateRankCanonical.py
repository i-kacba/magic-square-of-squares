"""Test the rank with tiny integrals relative to split canonical divisors."""
from fractions import Fraction
from itertools import combinations
from math import gcd

POINTS = [(0,0,1),(0,1,0),(0,1,1),(0,5,-9),(1,-1,1),(1,0,0),(1,1,-1),
          (3,-2,0),(3,-1,-3),(7,0,-6),(9,29,-45),(15,5,3),(21,-31,-49)]
# Coefficients and exponents in X,Y,Z.
QUARTIC = [(5,0,1,3),(4,0,2,2),(2,1,1,2),(-7,2,0,2),
           (-9,0,3,1),(10,1,2,1),(4,2,1,1),(-6,3,0,1),
           (3,2,2,0),(2,3,1,0)]


def f(q, diff=None):
    total = 0
    for c, *exponents in QUARTIC:
        if diff is not None:
            c *= exponents[diff]
            if not c:
                continue
            exponents[diff] -= 1
        for v, e in zip(q, exponents):
            c *= v**e
        total += c
    return total


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def canon(q, p):
    j = next(i for i in (2,1,0) if q[i] % p)
    return tuple(x * pow(q[j], -1, p) % p for x in q)


def mod_frac(x, m):
    return x.numerator * pow(x.denominator,-1,m) % m


def polynomial_shift(q, steps, coord, grad_coord, degree):
    # Coefficients of an affine polynomial evaluated in two truncated series.
    from itertools import product
    ans = [0] * (degree+1)
    for c,*exponents in QUARTIC:
        if grad_coord is not None:
            c *= exponents[grad_coord]
            if not c:
                continue
            exponents[grad_coord] -= 1
        terms = [c]
        for j in range(3):
            values = steps[j] if j in coord else [q[j]]
            for _ in range(exponents[j]):
                tmp = [0] * min(degree+1, len(terms)+len(values)-1)
                for a,b in product(range(len(terms)),range(len(values))):
                    if a+b < len(tmp):
                        tmp[a+b] += terms[a]*values[b]
                terms = tmp
        for i,v in enumerate(terms):
            ans[i] += v
    return ans


def local_log(q, P, p, precision, modulus):
    # Sequential parameterization based at a rational p-adic approximation q.
    k = next(i for i in (2,1,0) if q[i] % p)
    a,b = (k+1)%3, (k+2)%3
    sign = 1
    if f(q,b) % p == 0:
        a,b = b,a
        sign = -1
    series = [[q[j]] for j in range(3)]
    series[a] += [1]
    grad_inv = pow(f(q,b),-1,modulus)
    for i in range(1,precision):
        bad = polynomial_shift(q,series,(a,b),None,i)[i]
        series[b].append(-bad*grad_inv % modulus)
    denominator = polynomial_shift(q,series,(a,b),b,precision-1)
    h = (P[a]-q[a]) % modulus
    out = []
    for j in range(3):
        div = []
        for i in range(precision):
            div.append((sign*(series[j][i] if i < len(series[j]) else 0)
                        - sum(denominator[t]*div[i-t] for t in range(1,i+1)))
                       * grad_inv % modulus)
        total = sum(Fraction(c*h**i,i) for i,c in enumerate(div,1))
        out.append(mod_frac(total,p**precision))
    return tuple(out)


def lift(q, line, p, power):
    k = next(i for i in (2,1,0) if q[i] % p)
    a,b = (k+1)%3,(k+2)%3
    q = list(q)
    v = p
    for _ in range(1,power):
        c,d = f(q,a)%p,f(q,b)%p
        e,g = f(q)//v, dot(q,line)//v
        det = c*line[b]-d*line[a]
        inv = pow(det,-1,p)
        q[a] += v*((d*g-e*line[b])*inv % p)
        q[b] += v*((e*line[a]-c*g)*inv % p)
        v *= p
    assert f(q)%v == dot(q,line)%v == 0
    return q


def vector_rows(p, precision):
    # Extra digit compensates for division by a possible multiple of p.
    modulus = p**(precision+1)
    discs = {}
    coords = {}
    for P in POINTS:
        assert f(P)==0
        q = canon(P,p)
        k = next(i for i in (2,1,0) if q[i] % p)
        coords[P] = [v*pow(P[k],-1,modulus)%modulus for v in P]
        discs.setdefault(q,[]).append(P)
    rows = []
    for points in discs.values():
        for P,Q in combinations(points,2):
            rows.append(((P,Q),local_log(coords[Q],coords[P],p,precision,modulus)))
    lines = {canon(cross(q,r),p) for q,r in combinations(discs,2)}
    for line in sorted(lines):
        roots = [q for q in discs if dot(q,line)%p==0]
        if len(roots)!=4:
            continue
        points = [discs[q][0] for q in roots]
        logs = [local_log(lift(q,line,p,precision+1),coords[P],p,precision,modulus)
                for q,P in zip(roots,points)]
        rows.append((tuple(points),tuple(sum(v)%(p**precision) for v in zip(*logs))))
    return rows


def valuation(x,p):
    return 1+valuation(x//p,p) if x and x%p==0 else 0


def main():
    # The integration is valid for this precision: omitted h^n/n terms
    # have valuation at least precision for every n > precision.
    precision = 6
    primes = (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
    for p in primes:
        rows = vector_rows(p,precision)
        determinants = [(dot(cross(a[1],b[1]),c[1]),(a,b,c)) for a,b,c in combinations(rows,3)]
        decisive = [(valuation(d,p),witness) for d,witness in determinants if d % p**precision]
        print("prime",p,"tiny rows",len(rows),"independent triple",bool(decisive),flush=True)
        if decisive:
            v,witness = min(decisive)
            print("determinant valuation",v,"precision",precision,"rows",witness,flush=True)
            return
        if p==7:
            print("p=7 rows",rows,flush=True)


if __name__ == "__main__":
    main()

