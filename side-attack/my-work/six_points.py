# F_A: Y^2 = (X-m)(X+m)(X-(m+a)). Forced points at X in {0, a, b, -b, a+b, a-b} (all on the bounded real component).
# Real elliptic logarithm on that component: X = m cos(theta), z = int_0^theta dt / (2 sqrt(m+a-m cos t)).
# Relation modulo torsion among points  <=>  sum n_i z_i = 0 mod Omega (Omega = z at theta = pi), any signs of Y.
import numpy as np, itertools, random
xs, ws = np.polynomial.legendre.leggauss(400)
def z(X, m, a):
    th = np.arccos(X/m); t = 0.5*th*(xs+1)
    return 0.5*th*np.sum(ws/(2*np.sqrt(m+a-m*np.cos(t))))
def relations(m, a, b, R=3, tol=1e-9):
    X = [0.0, a, b, -b, a+b, a-b]
    zz = np.array([z(x, m, a) for x in X]); Om = z(-m, m, a)
    out = set()
    for n in itertools.product(range(-R, R+1), repeat=6):
        if not any(n): continue
        first = next(k for k in n if k)
        if first < 0: continue
        s = float(np.dot(n, zz)) / Om
        if abs(s - round(s)) < tol: out.add(n)
    return out
random.seed(7)
common = None
for trial in range(3):
    m = 1.0; a = random.uniform(0.05, 0.45); b = random.uniform(0.05, 0.45)
    r = relations(m, a, b)
    common = r if common is None else common & r
    print(f"trial {trial}: a={a:.4f} b={b:.4f} relations found: {len(r)}")
print("relations common to all trials (order of points: X = 0, a, b, -b, a+b, a-b):")
for n in sorted(common, key=lambda t: sum(abs(k) for k in t))[:12]: print("  ", n)
print("number of common relations:", len(common))
