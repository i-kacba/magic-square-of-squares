# Tangent and secant lifts of a square rectangle

## Forcing a fifth square in the seed

The Pythagorean triple `(728, 54, 730)` gives `x = 730² = 532900` and
`A = 2·728·54 = 78624`. Thus `x-A = 674²` and `x+A = 782²`. To obtain
a second pair of squares with gap `A`, take roots separated by 48 and
with sum `A/48 = 1638`. They are 795 and 843, so
`B = 795² - x = 99125` and `A+B = 177749 < x`. The rectangle has roots

```text
730  782
795  843
```

Of the five completion fields, exactly `x-A` has the same square class
as `x` at this seed. Its normalized root is `337/365`.

## Two quadrics and the cubic

Write `q = 1/x` and `C = A+B`. If `r_A² = 1+Aq`, `r_B² = 1+Bq`, and
`r_C² = 1+Cq`, the root ratios satisfy

```text
B(r_A² - 1) = A(r_B² - 1)
r_C² = r_A² + r_B² - 1
```

Conversely the two quadrics recover the three equations by taking
`q = (r_A² - 1)/A`. In projective coordinates `(r_0,r_A,r_B,r_C)`, the
columns of the two equations' coefficient matrix are `(A-B,1)`, `(B,-1)`,
`(-A,-1)`, and `(0,1)`. They are pairwise independent for `0<A<B`. The
Jacobian could lose rank only at a point with at most one nonzero
coordinate, and such a point cannot satisfy both equations. This is a
smooth intersection of two quadrics in projective 3-space, of genus 1.

With `c = ABC` the projection `(u,v) = (cq, c r_A r_B r_C)` gives

```text
v² = (u+BC)(u+AC)(u+AB).
```

The positive range `x>C` corresponds to `0<u<AB`. Let `P` be the
projection of the seed with all positive roots and let `O=(0,c)`. The
experiment takes the tangent at `P` and then the secants from `2P` to
`-O` and `O`. If `-e` is a root of the cubic, evaluating the difference
between the cubic and the square of a line there gives
`(u_1+e)(u_2+e)(u_3+e) = line(-e)²`. This explains the two steps. The
tangent gives square factors at `2P`. The subsequent secant restores
factors in the square classes of `e=BC,AC,AB` at each new point. The
exact signed roots for both lifts are checked in Lean.

## New lift and completion

The point `2P-O` gives
`x = 119087328046194543025/528621362360551 > 177749`. After multiplying
the four values by `528621362360551`, the rectangle has integer roots

```text
10912714055  12674764457
13095301470  14596206582
```

The other secant gives `x' = -x-C`. On the cubic, `2O=(-AB,0)` and
adding it sends `2P-O` to `2P+O`. In the shifted coordinate `U=u+AB`,
this torsion translation sends `U` to `(AB)²/U`, yielding the stated
reflection after passing back to `x`. Reversing the four slots and
negating the unnormalized entries recovers the first rectangle.

For this fixed pair of gaps, the remaining equations over the two quadrics
and `0<q<1/177749` are

```text
z₁² = 1 - 78624q
z₂² = 1 - 99125q
z₃² = 1 - 177749q
z₄² = 1 - 20501q
z₅² = 1 + 20501q
```

The normalized board uses the following offsets from 1, each multiplied
by `q`.

```text
 A      -C     B
 B-A     0     A-B
-B       C    -A
```

Lean proves that the range and `B≠2A` give nine distinct positive values.
All eight lines sum to 3 in normalized coordinates. The five equations are
necessary and sufficient for all entries of this board to be squares once
the rectangle has lifted. At each secant result all five proposed
completion values fail the rational square test. The negative reflected
parameter also fails the range test.

The exact arithmetic uses a single seed and its two secants. Lean 4.33.1
checks the lifts, the reflection, the completion criterion, and each
square test. The audited theorems use only `propext`, `Classical.choice`
and `Quot.sound`.
[Lean source](../lean/MagicSquareResearch/WitnessRectangle.lean) · [Experiment](../evidence/witness/rectangle_lift.py) · [Run output](../evidence/witness/rectangle_lift.log) · [Axiom audit](../evidence/witness/rectangle_lean.log)
