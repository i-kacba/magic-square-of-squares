# Mechanism D (Liouville in Z[sqrt2], no fixed primes):  claim  m - max(a,b) < 7 (m-a-b)^3.
# Uses only the seven entries  x1^2=m-a-b, y1^2=m+a-b, y2^2=m-a+b, y3^2=m+a+b, z1^2=m-b, z2^2=m-a, z3^2=m:
#   2 z_k^2 - y_k^2 = x1^2 (k=1,2,3)   and   z1^2 + z2^2 - z3^2 = x1^2.
# Proof: theta = sum_k s_k (z_k sqrt2 + y_k)^2, s=(+,+,-), equals 3 x1^2 + 2 sqrt2 W with W = y1 z1 + y2 z2 - y3 z3,
#   its conjugate theta' = 3 x1^2 - 2 sqrt2 W = sum_k s_k x1^4/(z_k sqrt2 + y_k)^2 has |theta'| < x1^4/zmin^2,
#   and N(theta) = 9 x1^4 - 8 W^2 is a nonzero integer.
# Test: enumerate all integer solutions of the sub-system with x1 <= X1 and z <= ZMAX and check every step.
import sys
from math import isqrt, sqrt, gcd
from collections import defaultdict
X1 = int(sys.argv[1]) if len(sys.argv) > 1 else 400
ZMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 10**7
tot = 0; worst = None; fails = 0; examples = []
for x1 in range(1, X1 + 1, 2):
    # all (y,z) with 2 z^2 - y^2 = x1^2, y,z>0, z<=ZMAX: orbits of fundamental solutions under (3+2sqrt2)
    sols = set()
    zlim = int(x1 * 2.5) + 2
    for z in range(1, zlim + 1):
        t = 2*z*z - x1*x1
        if t <= 0: continue
        y = isqrt(t)
        if y*y == t:
            yy, zz = y, z
            while zz <= ZMAX:
                sols.add((yy, zz)); yy, zz = 3*yy + 4*zz, 2*yy + 3*zz
            yy, zz = abs(3*y - 4*z), abs(-2*y + 3*z)
            while 0 < zz <= ZMAX:
                sols.add((yy, zz)); yy, zz = 3*yy + 4*zz, 2*yy + 3*zz
    sols = sorted(sols, key=lambda s: s[1])
    byz2 = {z*z: y for y, z in sols}
    zs = [z for _, z in sols]
    for i, z1 in enumerate(zs):
        for z2 in zs[i:]:
            t = z1*z1 + z2*z2 - x1*x1
            if t in byz2:
                z3 = isqrt(t); y1, y2, y3 = byz2[z1*z1], byz2[z2*z2], byz2[t]
                if z1 == x1 or z2 == x1: continue            # degenerate (b=0 or a=0)
                m = z3*z3; b = m - z1*z1; a = m - z2*z2
                assert m - a - b == x1*x1 and m + a - b == y1*y1 and m - a + b == y2*y2 and m + a + b == y3*y3
                W = y1*z1 + y2*z2 - y3*z3
                Nth = 9*x1**4 - 8*W*W
                thp = 3*x1*x1 - 2*sqrt(2)*W
                zmin = min(z1, z2)
                ok = (Nth != 0) and (zmin*zmin < 7*x1**6)
                tot += 1; fails += (not ok)
                ratio = zmin*zmin / x1**6
                if worst is None or ratio > worst[0]: worst = (ratio, x1, (m, a, b), Nth)
                if len(examples) < 8 and gcd(gcd(m, a), b) == 1: examples.append((x1, m, a, b, W, Nth))
print(f"seven-entry configurations found (x1<= {X1}, z<= {ZMAX}): {tot};  violations of  m-max(a,b) < 7 (m-a-b)^3 : {fails}")
print("largest observed (m-max(a,b))/(m-a-b)^3 =", worst)
for ex in examples: print("  primitive example x1=%d m=%d a=%d b=%d  W=%d  N(theta)=%d" % ex)
