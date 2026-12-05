# Five square tests in two rational parameters

The integer forms for the primitive triangle parameters are

```text
M = (m²+n²)(r²+s²)
A = (m²−n²) 2rs
B = 2mn (r²−s²).
```

The official problem is equivalent to finding four integers with `AB≠0` for which `M,M+A,M−A,M+B,M−B` are integer squares. The parameters in this criterion may have common factors and either sign. No extra inequality appears.

To obtain these parameters from a solution, take its two primitive triangles with hypotenuse product equal to the center. For either corner offset `d`, the opposite squares `e²±d` imply `4∣d` by reduction modulo 4. In a primitive triangle the two legs cannot both be even. The two even leg products therefore put the even legs in opposite positions. Euclid's parametrization, with the triangles exchanged if necessary, now yields the three displayed forms.

In the reverse direction, the four edge entries are squares by the polynomial identities in `four_edge_roots`. The two nonzero offsets and their corner pairs ensure the center is positive. If any entry of the resulting grid were zero, the opposite square would equal `2e²`, impossible since 2 is a rational nonsquare. The collision theorem then gives all nine distinct entries. [Euclidean criterion](../lean/MagicSquareResearch/EuclideanCriterion.lean) · [Edge identities](../lean/MagicSquareResearch/CircleHeight.lean) · [Collision proof](../lean/MagicSquareResearch/GridCollisions.lean) · [Kernel audit](../evidence/logs/EuclideanCriterion.log)

## Removing scale

Put `x=m/n` and `y=r/s`. Both denominators are nonzero since `AB≠0`. Dividing the three forms by `(ns)²` gives

```text
M = (x²+1)(y²+1)
A = 2y(x²−1)
B = 2x(y²−1).
```

Thus one may search two rational numbers for the same five rational squares and two nonzero offsets. Conversely the denominators of the two rational parameters restore all five integer square tests by a common square factor. A rational square which is an integer has an integer square root. [Rational criterion](../lean/MagicSquareResearch/RationalCornerTests.lean) · [Kernel audit](../evidence/logs/RationalCornerTests.log)
