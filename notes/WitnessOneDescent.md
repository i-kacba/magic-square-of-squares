# One descent and a prescribed edge pair

Let `A=1-u-v`, `B=1-u+v`, `C=1+u-v`, and `D=1+u+v`.
Once `1±u`, `1±v`, `AB`, and `CD` are squares in the positive
box, `AC` is the remaining product test. The secant reduction
uses rational roots of `AB`, `1-v²`, and `CD`. [Edge descent](../lean/MagicSquareResearch/EdgeDescent.lean) · [Secant reduction](../lean/MagicSquareResearch/CornerSecant.lean)

## The fixed slope -3/5

The slope `k=-3/5` lies in the canonical interval, has 2-adic valuation
zero, and is `1 mod 8`. With the secant parameter `p`, put `t=25p/4`
and rescale its sextic ordinate by `(25/4)³`. This gives

```text
w² = (t²-144)(t²-225)(t²-400).
```

The two elliptic quotients are obtained with `X=t²-144`, `Y=w`,
and with `x=-3600/t²`, `y=60w/t³`, respectively.

```text
E₊: Y² = X(X-81)(X-256),
E₋: y² = (x+9)(x+16)(x+25).
```

For `E₋`, the point `P=(0,60)` doubles to abscissa `-128639/14400`.
The integral short coordinates `x'=9x+150`, `y'=27y` give
`y'²=x'³-5211x'+31050`. The doubled abscissa becomes
`111361/1600`, so Lutz–Nagell implies `P` has infinite order.

The kernel proves that every affine rational point on the complementary quotient `E₊` has ordinate zero by explicit halving and a strict descent. The following independent argument obtains rank zero by the standard
2-isogeny descent for `Y²=X(X²+aX+b)`. Here `(a,b)=(-337,20736)`
and its companion is

```text
Y² = X(X+49)(X+625),   (a',b')=(674,30625).
```

The descent image is a subgroup of the signed square classes of
divisors of `b`. A class `d` is represented by a primitive solution
of `N²=dM⁴+aM²L²+(b/d)L⁴`. On `E₊`, real abscissae are nonnegative,
so only `1,2,3,6` are possible. The following congruences exclude
the remaining classes for `E₊`, and class `5` on its companion.

| Curve | Class | Obstruction modulus |
| --- | ---: | ---: |
| `E₊` | 2 | 25 |
| `E₊` | 3 | 81 |
| `E₊` | 6 | 81 |
| Companion | 5 | 32 |

Each congruence checks both charts `M=1` and `L=1`. At a prime power
one of the coprime coordinates is a unit. Dividing by its fourth
power preserves the square condition. On the companion, the
points `(-49,0)` and `(175,5600)` give classes `-1` and `7`.
These generate `±1,±7`. Each of the other allowed classes
`±5,±35` would generate `5` together with this subgroup. The two
image sizes are therefore 1 and 4, and the rank formula gives rank zero.

Good reductions at 11 and 19 give point counts 8 and 24, so the
rational torsion has order dividing 8. None of the three points
of order 2 is a double. At roots 0 and 81 a difference to another
root is negative, and the differences at 256 include 175, which
is nonsquare. The criterion for halving a point of order 2 thus
rules out order 4. All affine rational points on `E₊` have `Y=0`.
A secant with `u,v,p>0` has `w≠0`, so the slope `-3/5` cannot give
a positive lift. [Standard elliptic descent and torsion](https://doi.org/10.1007/978-3-319-18588-0)

Lean verifies the two projections, the local class exclusions for
primitive coordinates, the finite-field counts, the torsion square
tests, the positive-rank arithmetic input, and the implication from
`E₊(ℚ)` having only zero ordinates to the slope obstruction. The final kernel theorem `MagicSquareSecant35.plus_torsion` supplies the exact zero-ordinate premise directly. [Explicit descent](Secant35.md) · [Final audit](../evidence/logs/Secant35.log) The separate exact
control `P,2P,...,8P` on `E₋` contains no strictly negative abscissa
whose negative is a rational square. [Lean](../lean/MagicSquareResearch/WitnessOneDescent.lean) · [Audit](../evidence/witness/one_descent_lean.log) · [Arithmetic run](../evidence/witness/one_descent.log)

## A noncolliding two-circle control

Choose `u=4s(1-s²)/(1+s²)²`. Then `1±u` have roots
`(1-s²±2s)/(1+s²)`. Take `m²=1-u²` and a doubled abscissa `X`
on `Y²=X(X+1)(X+u²)`. With `a²=X`, `b²=X+1`, and `c²=X+u²`, set

```text
(x,y)=(c/b,m/b),  (z,w)=(ub/c,ma/c).
```

These are rational unit vectors with `xz=u` and `yw=v=m²a/(bc)`.
The remaining product of the second pair is
`(1-v)(1+v)=(X²+u²(3-u²)X+u²)/(bc)²`.

The seed search uses the prescribed small parameters of the first
edge conic. For reduced `u=A0/C0`, its integral model has factors
`X0`, `X0+C0²`, and `X0+A0²`. A prime appearing to odd order in
positive integral `X0` must divide `A0 C0`, since otherwise it divides
neither other factor. The search therefore visits only
`X0=d r²<=2 C0²` for squarefree divisors `d` of `A0 C0`.
It exhausted this range at `s=2/3` and stopped with the first
nondegenerate double at `s=1/4`.

For `s=1/4`, `u=240/289`. The point `(72/289,45144/83521)` gives
`X=132496/393129` after doubling. The two unit vectors are

```text
(183604/209525, 100947/209525),
(43500/45901, 14651/45901).
```

They give `v=1478974497/9617407025`, with `u,v>0`, `u+v<1`, and
all nine normalized board values distinct and positive. The roots
of `1-u` and `1+u` are `7/17` and `23/17`. All four products
`AB,CD,AC,BD` are squares. Both values `1-v,1+v` and each of
`A,B,C,D` fail the square test. The three rows, three columns,
and two diagonals all sum to 3. This control isolates the remaining
second pair in a construction enforcing the first pair and both
product classes. [Lean](../lean/MagicSquareResearch/WitnessOneDescentCircles.lean) · [Audit](../evidence/witness/one_descent_circles_lean.log) · [Run](../evidence/witness/one_descent_circles.log)
