
# Common rational translations of three magic boards

For each supplied positive, distinct integer board `c=(c_i)`,
this experiment varies the common **value** shift `T ∈ ℚ`.
The entries are `c_i+T`, with admissible interval `T>−min(c_i)`.
Their differences are unchanged. Each of the eight sums increases
by `3T`. If a cell is a rational square and `T=A/B` is reduced,
that cell has reduced denominator `B`, so `B` is a perfect square.
A full witness can be made integral by multiplying the translated
board by `B` and dividing out any common square factor.

The source shapes come from Bremner's seven-square board, a
five-square output of the common quadratic root map, and a
six-square output of the Pythagorean slope-pair construction.
Their absolute corner offset pairs are respectively
`(41496,138600)`, `(23256,50400)`, and `(470400,2639802)`.
The affine keys in the rank logs subtract the least cell from the
sorted nine values and divide the differences by their gcd. The
three keys are distinct. All tests are on the given integral scales,
and the conclusions extend to their positive rational-square
rescalings and dihedral images. [Inputs](../evidence/WitnessCommonShift.py) · [Bremner](WitnessBremnerPencil.md) · [Quadratic source](../lean/MagicSquareResearch/WitnessQuadraticMap.lean) · [Slope-pair source](WitnessSlopePairs.md)

## Split cubic projections

Choose three cells, with increasing values `c₀<c₁<c₂`. Remove
the greatest common square `d²` of their two positive differences.
The projection is

```text
X = (T+c₀)/d²,   u = (c₁−c₀)/d²,   v = (c₂−c₀)/d²
Y² = X(X+u)(X+v),   T = d²X−c₀.
```

If the three cells have roots `p₀,p₁,p₂`, their product
divided by `d³` is a possible ordinate. A point on the cubic
only certifies squarehood of the product. The search checks
all nine entries separately with integer square roots of reduced
numerators and denominators.

The normalized values satisfy
`(c_i+T)/(M+T)=1+(c_i−M)/(M+T)`, where `M` is the original
center. This is the fixed-slope ray in normalized coordinates,
including the radial direction in the Bremner pencil. Here the
absolute differences and their common scale are prescribed.
We compare the `j`-invariant of each projection against the two
standard slope cubics at that shape, the four earlier rectangle
maps at that shape (one model up to isomorphism), and the explicit
older rectangle-lift model. We omit a matching invariant and
reuse identical reduced gap pairs within each rank batch.
The rank and subgroup tests use other triplets of the nine fields.
The new scans omit the zero shift and omit arithmetic-progression
cubics from the positive-rank sweep. [Slope cubics](SlopeCurves.md) · [Rectangle maps](RectangleHeight.md) · [Fixed rectangle](WitnessRectangle.md) · [Earlier pencil](WitnessBremnerPencil.md)

## Global exclusions

Use row-major cell indices 0 through 8. For each shape there
are 84 triples. Twelve have an older invariant. The remaining
72 projections have 42 distinct reduced coefficient pairs per
shape. The PARI/GP `ellrank` lower and upper bounds agreed on each
of these models. The counts below are by triple.

| Shape | Rank 0 | Rank 1 | Rank 2 | Rank 3 | Rank 4 | Example rank-zero triple | Reduced `(u,v)` |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| Bremner | 6 | 25 | 37 | 4 | 0 | 036 | (24276,79674) |
| Quadratic | 14 | 35 | 23 | 0 | 0 | 025 | (1400,3446) |
| SlopePair | 19 | 25 | 22 | 3 | 3 | 016 | (2639802,5750004) |

In each rank-zero case `elltors` gives exactly the three affine
points with ordinate zero and the identity. All three cells would
have positive roots on an admissible board, forcing `Y≠0`.
One such triple excludes 9/9 for each shape at every rational `T`.
The rank computation is a descent bound, and the conclusion uses
no bound on `T` or on the new center root. [Rank cover](../evidence/WitnessCommonShiftCover.log) · [PARI/GP rank documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank)

The three disjoint triples 025, 346 and 178 for Quadratic, and
016, 235 and 478 for SlopePair, allow at most two squares per
triple. This proves an all-height bound of six squares on each
shape. For Bremner the six forbidden triples leave exactly one
seven-cell mask, 0124567, which is the original seven-square
mask. Eight or nine squares are impossible. The only six-slot
masks left for Quadratic and SlopePair are `024678` and `013578`,
respectively. The latter is the original SlopePair mask. Lean checks
the partition bounds and the seven-slot Bremner mask. [Lean reduction](../lean/MagicSquareResearch/WitnessCommonShift.lean) · [Cover counts](../evidence/WitnessCommonShiftCover.log)

## Positive-rank search

The named hypothesis on Bremner is that a nonzero shift preserves
its original seven square positions. We also evaluate all nine
cells on every candidate to detect square positions that change.

For a split cubic, the three square classes of `X,X+u,X+v`
form the split Kummer map, with the usual product of the other
two factors at a vanishing factor. We retain supplied generators
only when binary combinations of their classes are independent
modulo the torsion classes. This certifies independence over the
integers modulo torsion. We double each combination so that the
three factors pass the necessary square criteria. The integer
coefficients run in `[-b,b]` independently. We retain the
representative whose first nonzero coefficient is positive,
since simultaneous negation preserves `X`. These boxes concern
the explicitly logged subgroups.

The wide pass used `b=1` on every admitted positive-rank
non-arithmetic-progression projection supplying an independent
point. Each seed has three lexicographic slices `[0,28)`,
`[28,56)`, `[56,84)` of the list of triples. Counts of
distinct `T` are within each slice and summed over the three
slices. Aliases across slices can recur.

| Shape | Projections | Candidate shifts | Positive nonzero | At most squares |
| --- | ---: | ---: | ---: | ---: |
| Bremner | 58 | 171 | 114 | 4 |
| Quadratic | 51 | 114 | 75 | 4 |
| SlopePair | 42 | 231 | 194 | 4 |

Eight admissible positive-rank SlopePair projections supplied no
independent point in the initial `ellrank` search. The final counts and
independence data for the tested projections are in the sweep logs.
[Wide sweep](../evidence/WitnessCommonShiftSweepBremner0.log) · [Quadratic sweep](../evidence/WitnessCommonShiftSweepQuadratic0.log) · [SlopePair sweep](../evidence/WitnessCommonShiftSweepSlopePair0.log)

The targeted pass uses the following generators and boxes on
Bremner. The generators live in the reduced coordinates
given by the triple projection and the run checks their Kummer
independence.

| Slots | Rank | Generators (X,Y) | Box | Shifts tested | Positive nonzero | Largest score |
| --- | ---: | --- | --- | ---: | ---: | ---: |
| 017 | 1 | (−39389,3032953) | `[−8,8]` | 8 | 4 | 3 |
| 024 | 2 | (−38304,2681280), (25536,8043840) | `[−3,3]²` | 24 | 10 | 3 |

The mask of seven original squares persists as a global
possibility for a nonzero shift. The stated boxes contain no such
point. [Rank-one box](../evidence/WitnessCommonShiftLattice017.log) · [Rank-two box](../evidence/WitnessCommonShiftLattice024.log) · [Six-slot masks](../evidence/WitnessCommonShiftSixMasks.log)

## Four-factor check

On Bremner's sole remaining seven-slot mask, take the 35 choices
of four cells. With gaps `a,b,c>0` measured from the smallest
of the four, write `x=T+c₀` and `D=abc`. A square product
`w²=x(x+a)(x+b)(x+c)` maps to

```text
Z = D/x,   W = D w/x²,
W² = (Z+ab)(Z+ac)(Z+bc).
```

Seven additive rectangles and fifteen other choices matching an
earlier invariant are omitted. The remaining thirteen projections
use eleven distinct reduced models. Both the `T=0` point and the
point from one rational branch at infinity of the quartic have
infinite order on every tested model, certified by exact
`ellorder`. Thus none gives a rank-zero decision of this
seven-slot hypothesis. [Quartic projections](../evidence/WitnessCommonShiftQuartets.log)

## Exact controls

The largest score in the wide pass is four. Representative
translated boards give the following exact square slots.

| Shape | `T` | Square slots | Positive roots in slot order | Line sum |
| --- | ---: | --- | --- | ---: |
| Bremner | 41496 | 0567 | 425, 205, 289, 565 | 666363 |
| Quadratic | 23256 | 0457 | 325, 359, 235, 395 | 386643 |
| SlopePair | 470400 | 0158 | 2498, 700, 2402, 980 | 10800606 |

The explicit four-square Bremner control is

```text
180625  125017  360721
402217  222121   42025
 83521  319225  263617
```

A nonintegral control on slots 024 comes from four times the
second generator in the rank-two row. It has
`T = 85777261035164301 / 25699296100`. Its three square roots
in slot order are `(298919351,306563401,300697849)/160310`.
The denominator of the shift is `160310²`. This checks the
rational shift, its square-denominator clearing and the independent
tests on the other six fields.

Lean proves the translation identities, both projection
identities, the implication from zero ordinates to forbidden
triples, the Boolean mask bounds, and the two exact Bremner
controls. PARI/GP supplies the group ranks and torsion data.
The rank exclusions cover every rational shift on the three
specified absolute scales. The positive-rank computations
exhaust the stated coefficient boxes. [Lean source](../lean/MagicSquareResearch/WitnessCommonShift.lean) · [Axiom audit](../evidence/WitnessCommonShiftLean.log)
