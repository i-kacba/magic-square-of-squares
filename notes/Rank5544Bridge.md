# Rational descent at 5544/7225

The shifted curve is $y^2=x(x-e)(x-f)$, where $e=2175183219209$ and
$f=58081025406250$. The theorem `rankInput_iff_noCovers` proves that the
short-model `RankInput` is equivalent to the simultaneous insolubility of
the three affine rational quartics below. Coordinates with $qn=0$ are
excluded. Here $a=-e-f$ and $b=ef$.

```text
n² = d q⁴ + a q² + b/d       d ∈ {85, 9997, 849745}
```

[Original short and shifted models](../lean/MagicSquareResearch/Corner5544.lean) · [Equivalence and kernel audit](../evidence/logs/Rank5544BridgeCovers.log)

The kernel audits used Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Why the three covers suffice

Translation by a rational 2-torsion point gives one of four abscissae
$x$, $ef/x$, $e(x-f)/(x-e)$, or $f(x-e)/(x-f)$. Each translation preserves the
doubled abscissa. Applied to the sixteen certified abscissa classes, these
translations leave four representatives. For a point with square abscissa, `isogenous_classes` proves that its lift to the dual isogeny curve also has square abscissa. The two isogeny formulas then express $x-e$ and $x-f$ as rational squares.
[Translations](../lean/MagicSquareResearch/Rank5544BridgeCovers.lean) · [Split criterion](../lean/MagicSquareResearch/Rank5544Bridge.lean)

Writing $x=s^2, x-e=r^2, x-f=t^2$, the point with abscissa
$u=(s+r)(s+t)$ and ordinate $u(r+t)$ doubles to $x$.
On the split locus doubling strictly increases $\max(0,-v_2(x))$.
If all three nonidentity covers are empty, each half translates back to the
split locus. A split point of least measure would have a split half of smaller
measure. This proves the infinite-descent implication directly.
[Halving and valuation](../lean/MagicSquareResearch/Rank5544Bridge.lean) · [Kernel audit](../evidence/logs/Rank5544Bridge.log)

## Full diagonal covers

The shifted isogeny quartics based at $e$ give 64 signed possibilities
for the squareclass of $x-e$. Those based at $f$ give 64 for $x-f$.
The class product must be square. For each of the three normalized
first coordinates these tests leave two candidate pairs. The pair in the last column fails on both primitive charts modulo 121.

| First class | Remaining pair after reduction mod 121 | Excluded pair |
|---:|---:|---:|
| 85 | (−671, −57035) | (511, 43435) |
| 9997 | (44516641, 4453) | (−769769, −77) |
| 849745 | (−8027591, −68255) | (4268719, 36295) |

The theorem `rankInput_iff_three` identifies the same three quartic obstructions with the absence of primitive integral points satisfying `coverEquations` for `classA`, `classB` and their coordinatewise squareclass product `classAB`. All four coordinates of a point in this test must be nonzero. The integral lift has coprime homogenizing and first root coordinates, and the return map recovers a point of the original shifted curve.
[Other isogeny projections](../lean/MagicSquareResearch/Rank5544BridgeClasses.lean) · [Integral lift and return map](../lean/MagicSquareResearch/Rank5544BridgeTriples.lean) · [Top-level audit](../evidence/logs/Rank5544BridgeTriples.log)

## Direct tangent symbols

For a diagonal conic with coefficients $a,b,c$, let $P=(u,v,w)$,
$Q=(x,y,z)$ be integral points and $L=aux+bvy+cwz$. Then

```text
L (L−2aux) = −bc (vz−wy)².
```

At a good odd prime, both primitive points have at least two unit coordinates.
Choose a common unit coordinate for $u,x$. If the prime divides $L$,
the reflected factor is a unit, so $v_p(L)$ is even. This proves that the
local Hilbert product is 1 at every prime outside the original eleven, for
either order of the two generators. For each tangent, exact vanishing would
also force an explicitly nonsquare integer to be a rational square.
[Reflection identity](../lean/MagicSquareResearch/Rank5544BridgeSymbols.lean) · [Both covers and kernel audit](../evidence/logs/Rank5544BridgePairing.log)

On the first cover the local product at 5 is −1 at **every** primitive point.
The conics force the coordinate $t$ to be a unit. Exactly one of the first
and third tangents vanishes modulo 5, and its valuation is odd by reflection.
The other tangent has valuation zero. Both unit coefficients tested against
these tangents are quadratic nonresidues at 5.
[Forward local obstruction](../lean/MagicSquareResearch/Rank5544BridgeFive.lean)

On the second cover the reverse tangent points are
$(6,-12769,-1085365)$, $(-6,614125,614125)$, and $(-2,115989,1681)$, in the
cyclic coordinates of the original workshop. The stored local rows give
finite product +1 in this order. The real factor is −1 because the second and third
tangents have opposite signs at every primitive integral point. The reverse
local product at 13 is also −1 at every primitive integral point with
nonzero $t$.
[Reverse tangent data and real sign](../lean/MagicSquareResearch/Rank5544BridgePairing.lean) · [Reverse local obstruction](../lean/MagicSquareResearch/Rank5544BridgeThirteen.lean)

## Exclusion of the three covers

Rational Hilbert reciprocity applies to the tangent values of each hypothetical primitive point. The partner (77, −1, −77) gives total product −1 on A and AB. On B the partner (85, −671, −57035) gives four negative finite factors and a negative real factor. Thus all three covers are empty. Applying the infinite descent proves `rankInput5544`. For a grid of distinct squares with center e² and signed corner offsets a,b, both 7225|a| and 7225|b| differ from 5544e². Equivalently, neither diagonal can be a rational square multiple of (41², 85², 113²) in either order. [All local signs](Rank5544Places.md) · [Class B](Rank5544ClassB.md) · [Rank theorem](../lean/MagicSquareResearch/Rank5544BridgeConclusion.lean) · [Grid theorem](../lean/MagicSquareResearch/BremnerDiagonal.lean)
