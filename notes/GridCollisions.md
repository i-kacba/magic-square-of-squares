# Collisions in a positive grid of squares

For every integer midpoint `m`, if `m−2d, m−d, m+d, m+2d` are positive integer squares, then `d=0`. The midpoint can be nonsquare. In particular `D(e)` contains no pair `d,2d` for any center root `e`.

## Elliptic quotient

Write `p²=m²−d²` and `q²=m²−4d²` by multiplying opposite square entries. Positivity gives `m>0` and nonzero `p,q`. Then

```text
X = 4d²/m²,     Y = 4dpq/m³,     Y² = X(X−1)(X−4).
```

Every rational point on this cubic has zero ordinate. For nonzero ordinate the abscissa is positive. Its squarefree class divides 2 by integral quartic extraction. Class 2 would give the primitive equation `n²=2r⁴−5r²s²+2s⁴`, impossible modulo 3. Thus `x` is a square. Applying the same extraction to `x−1` on the shifted cubic shows its squarefree class divides 3. The curve equation gives the same class for `x−4`.

According to the four signed classes `1,−1,3,−3`, replace `x` by one of

```text
x,    4/x,    4(x−1)/(x−4),    (x−4)/(x−1).
```

The new abscissa and its differences from 1 and 4 are positive squares. Each substitution preserves `D(x)=(x²−4)²/(4x(x−1)(x−4))`, the abscissa of the double. Given an abscissa with three positive square factors `p²=x,q²=x−1,r²=x−4`, take positive roots and set `h=(p+q)(p+r)`. This yields a point with ordinate `(p+q)(p+r)(q+r)` and `D(h)=x`. Translating again gives a half with three positive square factors.

If such a half has negative dyadic valuation `j`, its double has valuation `j−2`. For an integral half the squares `x,x−1` force `x` to be a 2-adic unit by reduction modulo 4. Both `x−4` and `x²−4` are then units, so the double has valuation at most −2. Halving strictly decreases the nonnegative denominator exponent. The least such exponent would therefore give a contradiction. [Kernel proof](../lean/MagicSquareResearch/CollisionCurve.lean) · [Axiom audit](../evidence/logs/CollisionCurve.log)

## Application to the target

In the centered grid, equality of entries with both corner offsets nonzero forces `a=±b`, `a=±2b` or `b=±2a`. In each case two of the opposite-square pairs have offsets `d,2d` up to sign, for nonzero `d`. The four-term obstruction excludes all six cases. If either corner offset is zero, a corner repeats the center.

Thus a positive grid of squares has distinct entries exactly when both corner offsets are nonzero. On the two-triangle model with `HK=e²` the conditions are `ac ≠ 0`, `bd ≠ 0`, `|ac|+|bd| < e²` and squarehood of `e²±ac,e²±bd`. The residue filters at 7, 31 and 47 still apply to every primitive full grid. Existence of a pair of triangles meeting these conditions remains open. [Grid and exact target](../lean/MagicSquareResearch/GridCollisions.lean) · [Audit](../evidence/logs/GridCollisions.log)
