"""Finite controls for the Hadamard obstruction, not height bounds."""
from collections import defaultdict
from math import gcd, isqrt

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

def square(n):
    return n >= 0 and isqrt(n)**2 == n

print("Center-prime residue controls (1 mod 8)")
for p in range(17, 2000, 8):
    if not is_prime(p):
        continue
    h4 = {x**4 % p for x in range(1, p)}
    h8 = {x**8 % p for x in range(1, p)}
    ordinary = [t for t in sorted(h4) if (1+t)%p in h4 and (1-t)%p in h4]
    hadamard = [t for t in ordinary if (t*(1-t*t))%p in (h8 | {(-a)%p for a in h8})]
    if p < 160 or (ordinary and not hadamard):
        print(p, "fourth", ordinary, "Hadamard", hadamard)

print("Odd primitive equal-norm coordinate control")
by_norm = defaultdict(list)
for r in range(1, 1500):
    for s in range(2, r, 2):
        if r % 2 and gcd(r, s) == 1:
            by_norm[r*r+s*s].append((r,s))
controls = []
for n, rows in sorted(by_norm.items()):
    match = next(((r,s,t,v,isqrt((r*r-s*s)**2-(t*v)**2))
                 for r,s in rows for t,v in rows
                 if (r,s) != (t,v) and square((r*r-s*s)**2-(t*v)**2)), None)
    if match is not None and all(gcd(n, prior) == 1 for prior in controls):
        r,s,t,v,w = match
        print("control", n,(r,s),(t,v),w, "gcd", gcd(r*r-s*s,t*v))
        controls.append(n)
        if len(controls) == 2:
            break

print("Sample of the pair square test with both input norms prime")
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def fourth(a):
    s=mul(a,a)
    return mul(s,s)
def rnorm(a):
    return a[0]*a[0]+a[1]*a[1]

def deltas(a,b):
    P=mul(fourth(a),fourth(b))
    Q=mul(fourth(a),fourth((b[0],-b[1])))
    result=[]
    for (r,s),(t,v) in ((P,Q),(Q,P)):
        result.append(((r*r-s*s)**2-(t*v)**2,gcd(r*r-s*s,t*v)))
    return result

gens = [(r,s) for r in range(1, 60, 2) for s in range(2, 60, 2)
        if is_prime(r*r+s*s)]
both_counts = defaultdict(int)
control = None
gcd_control = None
for i,a in enumerate(gens):
    for b in gens[i+1:]:
        data=deltas(a,b)
        k=sum(square(n) for n,_ in data)
        both_counts[k]+=1
        if k and control is None:
            control=(a,b,data)
        if (gcd_control is None and rnorm(a) >= 29 and rnorm(b) >= 29
                and rnorm(a) % 8 == rnorm(b) % 8 and any(g>1 for _,g in data)):
            gcd_control=(a,b,data)
print("sample", len(gens), sorted(both_counts.items()), "square control", control)
print("gcd control", gcd_control)
for a,b in [((5,2),(1,6)), ((5,4),(1,8)), ((5,4),(5,8))]:
    print("pair", a,b,deltas(a,b))

