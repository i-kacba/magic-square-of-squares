"""Exact certificates for the two number-field examples and quaternion equations."""
import sympy as sp

def sums(m):
    return [sum(m.row(i)) for i in range(3)] + [sum(m.col(i)) for i in range(3)] + [
        sum(m[i, i] for i in range(3)),
        sum(m[i, 2-i] for i in range(3)),
    ]

quartic_roots = sp.Matrix([
    [23, sp.sqrt(17), 27],
    [25, 5*sp.sqrt(17), 15],
    [11, 7*sp.sqrt(17), sp.sqrt(321)],
])
quartic = quartic_roots.applyfunc(lambda x: x*x)
assert len(set(quartic)) == 9 and all(quartic)
assert sums(quartic) == [1275] * 8
print("Quartic grid:", quartic.tolist(), "sums:", sums(quartic))

# The norm and the two norm-equation checks for nonprincipality in Q(sqrt(321)).
assert 215**2 - 321*12**2 == 1
assert sp.sqrt(2*431) < 30 and 60/sp.sqrt(321) < 4
assert 8 % 3 == 2
assert all(sp.integer_nthroot(321*b*b-8, 2)[1] is False for b in (1, 2, 3))
assert (17**2 - 321) // 4 == -8
assert 80 % 2 == 0  # omega^2 - omega - 80 splits as omega(omega-1) mod 2.

def quaternion(w, x, y, z):
    return sp.Matrix([
        [w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
        [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
        [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z],
    ])

w,x,y,z=sp.symbols('w x y z')
n=w*w+x*x+y*y+z*z
main, anti = sums(quaternion(w,x,y,z).applyfunc(lambda j: j*j))[-2:]
s,t,p,q = w*w+y*y, x*x+z*z, w*w-y*y, x*x-z*z
assert sp.expand(main-n*n-2*(p*p+q*q-2*s*t)) == 0
assert sp.expand(anti-n*n-2*((s-t)**2-p*p-q*q)) == 0

r=sp.sqrt(3)
a,b=19+10*r,33+16*r
w,x,y,z=sp.sqrt(a),sp.Integer(1),7+4*r,sp.sqrt(b)
X=quaternion(w,x,y,z)
n=150+82*r
assert (X*X.T-n*n*sp.eye(3)).applyfunc(sp.simplify) == sp.zeros(3)
A,B,C,T=23632+13640*r,14224+8200*r,4816+2760*r,8*y*w*z
grid=sp.Matrix([[A,C-T,B+T],[C+T,B,A-T],[B-T,A+T,C]])
assert (X.applyfunc(lambda j: j*j)-grid).applyfunc(sp.simplify) == sp.zeros(3)
assert all(sp.expand(entry-3*B)==0 for entry in sums(grid))
assert sp.expand(a*a.subs(r,-r)) == 61
assert sp.expand(b*b.subs(r,-r)) == 321
assert all(not sp.integer_nthroot(v,2)[1] for v in (61,321,61*321))
assert 19**2 > 3*10**2 and 33**2 > 3*16**2
assert len({A,B,C}) == 3 and all(Aj != 0 for Aj in (A,B,C))
print("Orthogonal grid:", grid.tolist(), "sums:", [sp.expand(v) for v in sums(grid)])
