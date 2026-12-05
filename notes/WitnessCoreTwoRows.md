# Reconstruction from two canonical residual rows

This is a witness search for `MagicSquares.exists_magic_square_squares`.
Write $h_{ij}$ for the positive roots in the arithmetic rearrangement
`CubeCore.position`. Its squared entries $H_{ij}=h_{ij}^2$ have constant
horizontal and vertical steps. The row contents $d_i$ and column contents
$e_j$ are the respective gcds of the roots. In a primitive board,
$h_{ij}=d_i e_j c_{ij}$ for the canonical residual core $c$.
[Arithmetic rearrangement and contents](../lean/MagicSquareResearch/CubeCoreBoard.lean)

## Exact reconstruction

Given rows $c_0,c_1$, take the integer cross product $K$ of their
coordinatewise squares. Any positive completion with nonzero steps
has nonzero $K$. Its primitive kernel vector is
$(e_0^2,-2e_1^2,e_2^2)$ up to sign. Divide $K$ by its coordinate gcd,
choose the sign $(+,-,+)$, and test that the positive outer coordinates
and half the absolute middle coordinate are squares.

The stripped horizontal steps are
$B_i=e_1^2c_{i1}^2-e_0^2c_{i0}^2$ for $i=0,1$. They must be nonzero
and have the same sign. The reduced ratio $B_0/B_1$ must have square
numerator and denominator. Their positive roots give the minimal pair
$(d_1,d_0)$. With these factors, the first two root rows are
$d_i e_j c_{ij}$ and $H_{2j}=2H_{1j}-H_{0j}$.

A prime dividing both $d_0,d_1$ would divide all six roots and hence all
three remaining roots by that extrapolation. Thus their minimal ratio
captures the actual contents of a primitive board. The program tests the
third row for positive squares, then divides the nine roots by their
overall gcd. It recomputes the canonical contents and compares the six
input core entries. Finally it maps to physical positions, checks all
eight line sums and requires nine pairwise distinct entries.

## Direct enumeration

The alphabet is all 101 positive integers up to $301$ coprime to $6$.
Two roots in one column, after division by its column gcd, are coprime
in the two consecutive rows. A common prime in those two roots would
divide the third by extrapolation. The corresponding core entries in
the two rows are therefore coprime. Two residual entries in the same row
are also coprime. Any shared prime is odd, and the squared progression
would force divisibility throughout the row after division by its row
content.

Every square minor of the canonical core is divisible by $576=24^2$.
Since every alphabet entry is a unit modulo $576$, this requires the
three column pairs to have the same squared ratio modulo $576$.
For nonzero horizontal and vertical steps, the ratio $H_{0j}/H_{1j}$
is strictly monotone with the column index. Its direction is unchanged
by the positive ratio of the row factors. Sorting the column pairs
by their positive ratios therefore chooses one of the two horizontally
reversed representatives before taking their cross product. Both
orders of the two rows are retained. The position of the bounded rows
is the first outer row and the middle row of the arithmetic rearrangement.
Physical symmetries supply the corresponding outer-row reversal and
the cases with two consecutive columns. [Minor congruence](../lean/MagicSquareResearch/CubeCoreCongruence.lean)

The scan exhausted all 24 ratio buckets and 152,654,932 compatible
three-column representatives. Of these, 138 supplied the required
column-square vector. Seventy-four then failed the nonzero same-sign step
test and 60 failed the row-ratio test. Four gave two exact root rows.
Two extrapolations had a nonpositive entry, and the two positive grids
each had six squares. The program fed every retained lift to the third-row
test without a third-row core cap.

## Six-entry height proof for the progression catalogue

This estimate uses the input six entries. If $0<c_{ij}\le C$ for $i=0,1$,
each coordinate of $K$ is a difference of two nonnegative products
of squared core entries, so $|K_j|\le C^4$. Each $K_j$ is a minor of
these same two rows, so $576$ divides every coordinate.

The three true column contents have gcd $1$ by primitiveness of the
board. They are odd. Hence a prime dividing the three coordinates of
$V=(e_0^2,-2e_1^2,e_2^2)$ would be odd and would divide all three $e_j$.
Thus $V$ is a primitive integer vector. The two row equations give
$K=gV$ for a nonzero integer $g$, and $|g|=\gcd(K_0,K_1,K_2)$ is a
positive multiple of $576$. Therefore

$$
e_j^2\le |V_j|\le \frac{C^4}{576},
\qquad
\frac{h_{i1}}{d_i}=e_1c_{i1}\le\frac{C^3}{24}\quad(i=0,1).
$$

For a primitive increasing progression of positive squared roots
$(x^2,y^2,z^2)$, the legs $(z+x)/2,(z-x)/2$ and hypotenuse $y$
make a primitive Pythagorean triple. The legs have opposite parity
since their sum $z$ is odd. A shared prime would divide $x,y,z$.
Euclid's parametrization therefore gives $y=m^2+n^2$ for coprime
$m>n>0$ of opposite parity. The six-entry estimate justifies the
catalogue cuts $m\le\lfloor\sqrt{\lfloor C^3/24\rfloor}\rfloor$ and
$m^2+n^2\le\lfloor C^3/24\rfloor$.

## Reusing arithmetic progressions

The catalogue groups primitive squared progressions by the squarefree
part of their common difference $4mn(m-n)(m+n)$. If two differences
are $k s^2$ and $k t^2$, scaling the roots by $\operatorname{lcm}(s,t)/s$
and $\operatorname{lcm}(s,t)/t$ yields the minimal pair with equal step.
For canonical rows of a primitive board this is the actual pair.
The column gcds computed on the first two rows equal the full column
gcds whenever the third row is integral: any common divisor of those
two roots divides the third by $H_{2j}=2H_{1j}-H_{0j}$.
Thus the cap on the actual first six core entries can be checked
before searching for a square third row. The same candidate solver is
run on every retained pair.

| Two-row core cap $C$ | Largest $m$ | Primitive progressions | Pairs in one square class | Ordered lifts inside the cap | Positive grids |
|---:|---:|---:|---:|---:|---:|
| 301 | 1065 | 180830 | 2942 | 4 | 2 |
| 401 | 1639 | 427613 | 4640 | 6 | 3 |

At $C=301$ the four data records agree exactly with the direct scan,
including the reconstructed roots, extrapolated values and contents.
At $C=401$ the two additional lifts have maximum input core $353$.
One has a nonpositive extrapolation, and the other is the six-square
control below. These are complete program enumerations of the stated
catalogues, using the six-entry proof for coverage of witnesses.

A separate replay without a core cap uses $m\le256$. Among 13,332 primitive
progressions it finds 624 pairs in a shared square class. The 160 scaled
pairs whose six roots are coprime to $6$ give 320 ordered lifts. Of these,
178 positive grids have six squares, one positive grid has seven, and
141 extrapolations have a nonpositive entry.

## Comparison with centre-height searches

The six-entry estimate also gives $|B_i|\le C^6/576$. The reduced square
ratio bounds both $d_0,d_1$ by $C^3/24$. A primitive witness in the
two-row range therefore has centre root
$h_{11}=d_1 e_1 c_{11}\le C^6/576$. The conditional ceilings are
$1{,}291{,}149{,}377{,}346$ at $C=301$ and
$7{,}218{,}446{,}670{,}837$ at $C=401$. The largest centre root among
actual lifts is $197$ at the first cap and $725$ at the second.

A centre-root range through $5\cdot10^{12}$ appears in the established
search notes, and MagicNumbers reports $10^{15}$ subject to its filters
and computational assumptions. Here the guarantee for arbitrary
$e=h_{11}$ follows only when $2e^2\le C^2$, since each entry is strictly
below $2e^2$ on a positive board. That guarantees coverage through $212$
or $283$, respectively. Higher centres are covered when their six input
residual entries fit the cap. The existing sharper cubic physical-root
bound has a separate hypothesis of a cap on all nine core entries.
[Earlier height ranges](../evidence/witness/README.md) · [Full-core theorem](../lean/MagicSquareResearch/CubeCorePhysicalHeight.lean)

## Controls

The two nonunit input rows $(47,353,71)$ and $(127,145,23)$ recover
column contents $(1,1,7)$ and row contents $(1,5)$. The exact root rows
are $(47,353,497)$ and $(635,725,805)$. All eight sums of the
extrapolated physical grid are $1576875$. The third row consists
of $804241,926641,1049041$ and has no square entry. Lean checks the
cross product, gcd, squared ratio, exact roots, sums and nonsquares.

Identical input rows reject on rank. The input $(1,1,5),(1,7,1)$ rejects
on the kernel signs. Separate final-guard controls start from a repeated
nine-square board to exercise rejection for repeated entries and for
inconsistent reported core entries. Lean checks the rank-zero and
repeated-board controls.

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py solve 47 353 71 127 145 23
for a in 0 4 8 12 16 20; do
  env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py scan 301 "$a" "$((a+4))"
done
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py triples 256
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py recycle 301
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreTwoRows.py recycle 401
lake build +MagicSquareResearch.WitnessCoreTwoRows
```
