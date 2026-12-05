
# Secant sections in signed-root coordinates

This search uses the projective space of **all nine** signed rational
roots. Its source points already satisfy all eight magic sums and
have three distinct square values. The earlier double-seed pencil
interpolates grid values, quadratic interpolation prescribes only two
root coordinates in a normalized grid, and the EFE secants intersect a
plane quartic in quotient coordinates. Here each of the nine roots
is a linear form in the same projective coefficients. [Double seed](WitnessDoubleSeed.md) · [Quadratic interpolation](WitnessQuadraticInterpolation.md) · [EFE secants](../evidence/EFECoordinateRankSecants.py)

## Equations and exact tests

Use row-major indices `0,…,8`. For a vector of **values** `z`, set

```text
L(z) = (z₁+z₀+z₂−3z₄, z₃+z₀−z₂−z₄, z₅−z₀+z₂−z₄,
        z₆+z₂−2z₄, z₇−z₀−z₂+z₄, z₈+z₀−2z₄).
```

The six entries determine the six other coordinates from
`(z₀,z₂,z₄)`. With `Q(r)=L(r²)` (coordinatewise squaring),
`Q(r)=0` is equivalent to all eight line sums being `3r₄²`.
For magic root seeds `P_i`,

```text
Q(Σ λ_i P_i) = 2 Σ_(i<j) (λ_i λ_j) L(P_i P_j).
```

On each coefficient support, the columns of the restricted matrix
are `L(P_i P_j)`. Full column rank forces at most one nonzero
coefficient. The code certifies full rank modulo 65521, which
certifies a nonzero integer minor. When reduction fails to certify
full rank, the code uses rational linear algebra. A shared pair of
equal or opposite coordinate functionals already forces a collision.

For a three-point support, a kernel vector `(a,b,c)` with three
nonzero coordinates is projectively realized by `(ab,ac,bc)`. For
four points the ordering is `(01,02,03,12,13,23)`. A vector
`(a,b,c,d,e,f)` with six nonzero coordinates is realizable exactly
when `af=be=cd`, in which case `(ab,ad,bd,be)` realizes it.
Zero components correspond to smaller supports or an incompatible
product vector. The rank and collision certificates below settle the
tested families without a height bound on `λ`. The rank-deficient
controls retain their actual rational solutions. The scanner checks
nonzero roots, nine distinct squares and all eight sums before
reporting a primitive positive integer witness. [Lean certificate](../lean/MagicSquareResearch/WitnessRootSecants.lean) · [Search code](../evidence/WitnessRootSecants.py)

## Finite range

A source triple `(e,l,h)` has `0<l<e<h` and `l²+h²=2e²`.
The two templates are

```text
A+ = (h,l,e, l,e,h, e,h,l)     B+ = (e,l,h, h,e,l, l,h,e).
```

The minus versions exchange `l,h`. The following table specifies
the unsigned sources, in order.

| Family | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| `same` | `(25,17,31) A+` | `(65,47,79) A+` | `(145,119,167) A+` | |
| `mixed` | `(25,17,31) A+` | `(65,47,79) B+` | `(145,119,167) A−` | |
| `reverse` | `(25,17,31) A+` | `(145,119,167) B−` | `(257,223,287) B+` | |
| `space` | `(25,17,31) A+` | `(65,47,79) B+` | `(145,119,167) A−` | `(257,223,287) B−` |

Every seed can be scaled to center root 1. We keep the integer
representatives to make the certificates smaller. Fix the center root
positive in each seed and the first mask to zero by a common
coordinate sign change, which preserves every square. The three
plane templates each admit all `256²` relative masks. In `space`,
each of the three other seeds independently has a mask of weight
at most two, giving `37³` tuples. These are counts of
configurations. Multiple configurations can describe the same
geometry.

| Full coefficient support | Configurations | Certificate |
| --- | ---: | --- |
| `same` plane | 65,536 | 62,080 forced collisions, 3,456 rank 3 |
| `mixed` plane | 65,536 | 65,536 rank 3 |
| `reverse` plane | 65,536 | 65,536 rank 3 |
| `space` 3-space | 50,653 | 50,653 rank 6 |

On two-point supports of the plane templates there are 2,304
relative masks, with 1,024 rank-one secants and 1,280 forced
collisions. In `space`, three-point supports have 22,486 relative
mask tuples, all rank 3. Two-point supports have 600 tuples,
with 400 rank-one secants and 200 forced collisions. Relative masks
are deduplicated separately on each subset. The one-point
supports are the source points and have repeated squares.
The finite scope is a source and mask domain. It covers points on
these sections at arbitrary projective height and makes no census
claim about other sections or about an interval of center roots.
[Plane logs](../evidence/WitnessRootSecantsSame.log) · [Mixed log](../evidence/WitnessRootSecantsMixed1.log) · [Reverse log](../evidence/WitnessRootSecantsReverse.log) · [3-space logs](../evidence/WitnessRootSecantsSpace2.log) · [Three-point supports](../evidence/WitnessRootSecantsSpaceTri.log) · [Two-point supports](../evidence/WitnessRootSecantsSpaceLines.log) · [Published ranges](Literature.md)

## Sign rectangles and the next filter

Take `U` from the first `space` source and `V` from the second,
with all 256 masks on `V`. For a subset `J` of the eight
noncentral cells, let `S` flip exactly its coordinates and use the
four seeds `(U,SU,V,SV)`. The two within-source columns, `L(UV)` and `L(U(SV))`
span all six polar columns, so the rank is at most four. The four seed vectors are independent precisely
when `U,V` are nonproportional on both blocks.

On the complement of `J`, a root vector is `αU+βV` with
`α=λ₀+λ₁`, `β=λ₂+λ₃`. Hence `Q=0` implies
`2αβ L(UV) ∈ span{L(e_j):j∈J}`, with `e_j` the coordinate
vectors. If the span omits `L(UV)`, one coefficient must cancel.
Four or more cells in the complement then share at most
three square values. The argument exchanges the two blocks as
well, using `λ₀−λ₁, λ₂−λ₃` on `J`. In particular, whenever
both blocks have size at least four, membership in **both**
coordinate-column spans is necessary for nine distinct squares.
The Lean weighted obstruction formalizes the equivalent dual
test, using a row combination that vanishes on one block and
detects the mixed term on the other.

For `|J|=2,3,4` all 39,424 configurations have independent seeds
and are excluded by the complement certificate. They include
rank-3 examples. The obstruction holds for every coefficient
support at once. [Rectangle logs](../evidence/WitnessRootSecantsRect0.log) · [Lean certificate](../lean/MagicSquareResearch/WitnessRootSecants.lean)

The same source pair was also tested for all 14,336 configurations
with `|J|=5` (all `256 × C(8,5)` choices). Every basis is independent
and the four-cell complement certificate excludes every configuration.
This range includes rank-4 examples, such as unmasked `V` with
`J={0,1,2,3,5}`. The two-block test supplies a necessary filter
for new source pairs. With six switches the complement has only
three cells, so a cancellation branch there can survive the
collision test only when the surviving source has three distinct
squared values on those cells. [Five-switch logs](../evidence/WitnessRootSecantsRect5Part0.log) · [Final batch](../evidence/WitnessRootSecantsRect5Part3.log)

## Rational controls

The mask-zero `same` plane has polar rank 1. Coefficients
`(64/5,−9,18/5)` give the fourth point
`(287,223,257,223,257,287,257,287,223)` on its conic of
repeated-square grids. Its projective point differs from all three
sources. The triple also serves as a seed in the other templates.
The plane has a collision throughout.

The rectangle with unmasked `V` and `J={0,1}` has polar rank 3
and an independent basis. Its full-support coefficients
`(3055,−3055,−1105,1457)/352` give
`(65,−47,79,79,65,47,47,79,65)`. Squaring gives the original
unsigned `V` board. Both controls have all eight magic sums
and repeat square values. [Exact controls](../evidence/WitnessRootSecantsControl.log) · [Lean audit](../evidence/WitnessRootSecantsLean.log)

None of the tested sections contains a positive magic square with
nine distinct values. The finite census is carried out by the
exact scanner. Lean proves the reduction, the block obstruction
and the reported controls.
