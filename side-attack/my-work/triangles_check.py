# Six "unitarity triangles" of a semi-magic square of squares: common 16*Area^2 = J,
# and the binary form h(t) = prod(t-Q_j) - prod(t-P_i) of discriminant -J.
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, gcd
import subprocess
def factorint(n):
    return subprocess.run(["factor", str(n)], capture_output=True, text=True).stdout.strip()

def heron16(p, q, r):
    return (p+q+r)*(-p+q+r)*(p-q+r)*(p+q-r)

def report(name, R):
    print("==", name)
    S = [sum(x*x for x in row) for row in R] + [sum(R[i][j]**2 for i in range(3)) for j in range(3)]
    print(" line sums:", S)
    Js = []
    for (i, k) in combinations(range(3), 2):
        sides = [R[i][j]*R[k][j] for j in range(3)]
        Js.append(("rows%d%d" % (i, k), sides, heron16(*sides)))
    for (j, l) in combinations(range(3), 2):
        sides = [R[i][j]*R[i][l] for i in range(3)]
        Js.append(("cols%d%d" % (j, l), sides, heron16(*sides)))
    for tag, sides, J in Js:
        p, q, r = sides
        fac4 = (p+q+r, -p+q+r, p-q+r, p+q-r)
        print(" ", tag, sides, "J =", J, " four factors:", fac4)
    J = Js[0][2]
    print(" all equal:", len({j for _, _, j in Js}) == 1, " J =", J, " factor:", factorint(abs(J)) if J else 0)

# Bremner's square: rows, columns and one diagonal magic (sum 147^2)
report("Bremner 7-line", [[127, 46, 58], [2, 113, 94], [74, 82, 97]])
# Lucas-type orthogonal example (rows/cols only): from rotation matrix (1/3)[[1,2,2],[2,1,-2],[2,-2,1]] scaled -> repeated entries, J should be 0
report("orthogonal 1,2,2", [[1, 2, 2], [2, 1, 2], [2, 2, 1]])
# Lucas family p,q,r,s = 1,2,4,6? generic quaternion rotation
def lucas(p, q, r, s):
    return [[abs(p*p+q*q-r*r-s*s), abs(2*(q*r+p*s)), abs(2*(q*s-p*r))],
            [abs(2*(q*r-p*s)), abs(p*p-q*q+r*r-s*s), abs(2*(r*s+p*q))],
            [abs(2*(q*s+p*r)), abs(2*(r*s-p*q)), abs(p*p-q*q-r*r+s*s)]]
report("Lucas (1,2,4,6)", lucas(1, 2, 4, 6))
