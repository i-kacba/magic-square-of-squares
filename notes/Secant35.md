# Kernel proof for the secant slope −3/5

The target from `MagicSquares.Witness.OneDescent` is
```text
eplus x y : y² = x(x−81)(x−256)  ⇒  y=0.
```
The proof uses the companion curve
`w²=z(z+49)(z+625)`, explicit rational halving and a dyadic
descent on the abscissa.

## Squareclasses

The shifted cubic on the plus curve has parameters
`(a,b)=(-337,20736)`, with `20736=144²`. A nonzero abscissa is
positive. Its positive squarefree class is a divisor of 6 by the
quartic extraction in `Descent195Classes`. The certificates in
`WitnessOneDescent` exclude 2 modulo 25 and 3 and 6 modulo 81.
Thus the abscissa is a square.

On the companion, the squarefree class divides 35. Both quartic charts
modulo 64 exclude `−35,−5,5,35`, leaving `1,−1,7,−7`.
The primitive integral quartic has a unit in at least one of its two
coordinates modulo 64, so the two affine charts cover the test.

## Halving

For a point on the plus curve with `x=s²` and nonzero ordinate,
put `z=(4x−674+4y/s)/2` and `w=2sz`. Then `z≠0`, the point
`(z,w)` is on the companion and
```text
x = (z+674+30625/z)/4
x−81 = (z+175)²/(4z)
x−256 = (z−175)²/(4z).
```
The last two quantities have the class of `z`. According as that
class is `1,−1,7,−7`, take the following abscissa.
```text
x
20736/x
256(x−81)/(x−256)
81(x−256)/(x−81)
```
In each case the new abscissa and its differences from 81 and 256
are nonzero squares. The four substitutions preserve the duplication
function
`D(x)=(x²−20736)²/(4x(x−81)(x−256))`.

Call an abscissa with these three nonzero square factors split.
Given a split abscissa, the same companion lift yields `z=t²` by
the formula for `x−81`. The number `h=(z+337+w/t)/2` satisfies
`h²−(z+337)h+20736=0`, so `(h,th)` is on the plus curve with
nonzero ordinate. Substitution gives `D(h)=x`. Choosing the split
representative of `h` gives a split abscissa `u` with `D(u)=x`.

## Strict decrease

For a split `u` of negative dyadic valuation `j`, both differences
from 81 and 256 have valuation `j`, and `u²−20736` has valuation
`2j`. Hence `ord₂ D(u)=j−2`.

If a split `u` is dyadically integral, write `u=s²` and
`u−81=t²` with reduced rational roots. Their denominators agree
because subtracting an integer preserves the reduced denominator.
The common denominator is odd by dyadic integrality. The difference
of their squared numerators is 81 times the squared denominator,
so the numerator of `s` is odd modulo 4. Thus `ord₂(u)=0`.
Both `u−256` and `u²−20736` are units, and `u−81` is integral.
Consequently `ord₂ D(u)≤−2`.

The nonnegative integer `max(0,−ord₂ u)` therefore strictly
decreases under the explicit halving operation. Its least possible
value among split abscissae, obtained using `Nat.find`, gives a
contradiction. Any nonzero ordinate would give a split representative,
so all rational ordinates on the plus curve are zero.

## Lean verification

`MagicSquareSecant35.original_square` and `dual_classes` certify
the squareclass restrictions. `split_representative` and
`split_halves` give the coordinate substitutions, and `dup_valuation`
checks the strict descent inequality. The final declaration
`MagicSquareSecant35.plus_torsion` supplies the exact premise to
`MagicSquares.Witness.OneDescent.slope_exclusion_of_plus_torsion`.
Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound`.
[Proof](../lean/MagicSquareResearch/Secant35.lean) · [Kernel audit](../evidence/logs/Secant35.log)

