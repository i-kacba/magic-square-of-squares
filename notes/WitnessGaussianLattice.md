
# A rank-four lattice of Gaussian units from partial grids

For MagicSquares.exists_magic_square_squares, take an opposite
square pair with integer roots lo, hi and common centre root e.
The normalized Gaussian number

    u = (hi+lo + i(hi−lo))/(2e)

has norm one, and d=|Im(u²)| gives the opposite values 1−d
and 1+d as rational squares. This remains true for products
and inverses of such units.

## Inputs and independence

Coordinates below are primitive triples (A,B,C) representing
(A+iB)/C. The opposite entries in the source grids were
checked by position, along with positivity, distinctness
and all eight source sums.

| Source | e | (lo, hi) | (A,B,C) |
| --- | ---: | --- | --- |
| Bremner seven-square board, middle column | 425 | (289,527) | (24,7,25) |
| Quadratic-map control, antidiagonal | 325 | (235,395) | (63,16,65) |
| Reciprocal five-root control, antidiagonal | 37265 | (32335,41615) | (255,32,257) |
| Centre-first third multiple, middle row | 194521697485 | (23768880497,274066455271) | (148917667884,125148787387,194521697485) |

[Bremner](WitnessBremnerPencil.md) · [Quadratic map](WitnessQuadraticMap.md)
· [Five roots](WitnessFiveRoot.md) · [Centre first](WitnessCenterFirst.md)

Use Gaussian primes 1+2i, 2+3i, 1+16i and 34+385i, of
norms 5, 13, 257 and 149381. Recursive Gaussian division on
each numerator, minus the corresponding valuation of its
rational denominator, gives the matrix

    −2    1    0   −1
     0   −1    0    0
     0    0   −1    0
     0    0    0   −1

Thus a product of the four generators can have torsion only
at the zero exponent vector. Replacing a vector by its
negative conjugates its product and preserves the absolute
offset. Keep the representative whose first nonzero exponent
is positive. If two products have the same |Im(u²)|, their
squares differ only by a sign and possible conjugation, so
the products differ by a Gaussian fourth root of unity and
possible conjugation. Independence proves that they have the
same vector or opposite vectors. The replay verifies that the
resulting offsets are distinct and nonzero.
[Gaussian valuation audit](../evidence/WitnessGaussianLatticeGenerators.log)

## Exact range and arithmetic

Choose two distinct exponent vectors independently from
the canonical half of [−5,5]^4. There are 7320 nonzero
representatives and 26,787,540 unordered pairs. The run
grew through bounds 1, 2, 3, 4 and 5, testing each pair
only in the shell of its greater exponent height. The
sort key is the maximum absolute exponent followed by the
vector. Thus the sorted lists have compatible prefixes.

The first three index intervals are [0,40), [40,312) and
[312,1200). The fourth shell uses boundaries 1200, 1950,
2470, 2900, 3280. The fifth uses 3280, 4015, 4635, 5180,
5675, 6125, 6550, 6950, 7320. An index i in a slice is
compared with every earlier index j<i.

Each unit triple is reduced, so its offset is D/C² with
D=|2AB| and gcd(D,C²)=1, as checked by the replay. For two
such heights C₁,C₂, let R=lcm(C₁,C₂). Multiplying all fields
by R² gives the integer offsets X,Y and centre R². Because
C₁² and C₂² are the reduced offset denominators, R is the
primitive centre root. The chamber X+Y<R² guarantees
positivity. Distinct positive offsets collide with another
field only if one is twice the other. The four remaining
integer fields are R²−X−Y, R²−X+Y, R²+X−Y and R²+X+Y.
Square residues modulo 256 and 63 reject individual fields,
and integer square root checks the survivors independently.
Scaling by R² preserves rational squarehood.

## Relation to earlier ranges

The fixed relative-phase experiment used powers 1,z,z³ of
one phase and solved for a common rotation. Here the two
units vary independently in a four-generator product set.
The triangle criterion and Gaussian-pair search share the
centred-grid equations. Their two triangles force the four
edge squares and the finite Gaussian-pair scopes take
hypotenuses sm²,sn² for s=73 or 137 and m,n≤4096. Here the
four corner squares are forced and the four edges tested.
The previous quartic lattice varied multiples of two
points on an elliptic curve over fixed slope fibres. The
present multiplication is in the norm-one torus.

Exclude C=289 and the fixed offsets 24/25, 5544/7225,
2184/7225 and 120/169. Omit pairs with both unit heights at
most 5,500,000, the boundary of the cited Schwarz primitive
triangle catalogue. Omit primitive centres R≤10^15, the
reported complete MagicNumbers range for full squares.
That bound concerns the centre root and asserts nothing
about the best partial grid. A timing pilot used the unit
height cutoff first, and the final shell logs include the
centre threshold as well.

The restricted Schwarz p²qr scan is disjoint above the
centre cutoff. With a nonzero fourth exponent the centre
has the three primes 137, 1901 and 149381 to the same
positive exponent. With fourth exponent zero the support
is contained in 5, 13 and 257, where any p²qr centre is
below the cutoff. The report's common-difference bounds
use a different variable. The experiment makes no claim
to exhaust any interval of centre roots or unit heights.
[Relative phases](WitnessRotation.md) · [Triangles](../lean/MagicSquareResearch/TriangleCriterion.lean)
· [Gaussian pairs](WitnessGaussianPair.md) · [Quartic lattice](WitnessQuarticLattice.md)
· [Published bounds](Literature.md)

## Result and control

| Shell | Raw pairs | Positive distinct boards tested | Both unit heights above 5,500,000 |
| ---: | ---: | ---: | ---: |
| 1 | 780 | 58 | 12 |
| 2 | 47,736 | 11,902 | 9,612 |
| 3 | 670,884 | 171,049 | 160,770 |
| 4 | 4,658,160 | 1,210,036 | 1,177,374 |
| 5 | 21,409,980 | 5,584,462 | 5,521,413 |
| Total | 26,787,540 | 6,977,507 | 6,869,181 |

The filters omit 1770 pairs by unit height, another 44982
by centre root, and 19763281 by positivity. No reserved
offset or positive collision occurred. Among the accepted
pairs no edge was square, so the exact attained maximum
is five. The largest tested primitive centre is
(25·65·257·194521697485)^5, with its decimal value in the
summary.

The smallest centre among the tied boards is
1111146840373817 at vectors (0,1,0,1) and (2,4,0,0).
Among boards with both unit heights above the old catalogue,
the smallest centre is 1120588366015625 at vectors
(3,−2,−3,0) and (4,0,−1,0). Their unit heights are
1120588366015625 and 100390625. The latter board is

    1307315059906455939699050499169      73348798626525050764397272897   2386490999615724036849784649809
    2334894225758836439588478291265    1255718286049568342437744140625   176542346340300245287009989985
    124945572483412648025703631441    2438087773472611634111091008353  1204121512192680745176437782081

All eight sums are 3767154858148705027313232421875. Both
boards are verified in Lean, including membership in the
exponent box, the Gaussian products, centre normalizations,
positivity, pairwise distinctness and the squares at
exactly the five indicated positions. The generic lemmas
verify construction from roots, closure under products and
inverse powers, and the four remaining square tests.
[Full scope and both boards](../evidence/WitnessGaussianLatticeSummary.log)
· [Replay](../evidence/WitnessGaussianLattice.py) · [Lean](../lean/MagicSquareResearch/WitnessGaussianLattice.lean)
· [Axiom audit](../evidence/WitnessGaussianLatticeLean.log)
