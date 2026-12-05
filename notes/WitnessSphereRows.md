
# Rotating three distinct rational representations of 3

For MagicSquares.exists_magic_square_squares, take three positive
rational root rows of squared norm 3. Right multiplication by a
common rational orthogonal matrix preserves these row sums and
keeps every cell a square. The centre root of any full grid is
now 1 up to sign, so these rows pass the centre-square obstruction
for the earlier rotations.

## Seed construction

| Seed | Positive root rows | Middle-row offset |
| --- | --- | ---: |
| Bremner splice | (373/425, 17/25, 113/85), (1/29, 1, 41/29), (49/125, 31/25, 143/125) | 840/841 |
| Balanced | (163/221, 23/65, 1687/1105), (47/65, 1, 79/65), (133/169, 89/65, 601/845) | 2016/4225 |
| Secants | (7/9, 5/9, 13/9), (23/65, 1, 89/65), (5/7, 1/7, 11/7) | 3696/4225 |
| Infinity | (371/221, 798887/6710665, 2747959/6710665), (23/65, 1, 89/65), (5/481, 8672071/14605565, 23764253/14605565) | 3696/4225 |

All rows of each seed give distinct representations of 3 even
after permutation and have pairwise distinct entries within the row.
The Bremner splice keeps the top row of the seven-square grid
and samples the circle for the remaining two entries of a row
with second entry 31/25. Balanced constructs its two outer rows
from the chosen second-column pair using independent rational
rotations in the first and third entries. Both splices have second
column of squared norm 3. The secant rows are the second intersections
through (1,1,1) in directions (1,2,-2) and (1,3,-2).
Infinity starts with a different pair of outer rows with second-column
norm 3, then reflects in the normal (0,−b,1). The reflection fixes
the middle row and sends e₂ to the conic point [0:1]. The listed
seed uses the absolute values of its entries.
[Source for the splice](WitnessBremnerPencil.md)

For each positive seed the sixteen sign masks fix the middle
row and column positive, with other sign bits in row order.
Row signs disappear after squaring and input column signs can
be absorbed into the rotation up to a global minus sign.
The output sign of the central root can be fixed to +1 by changing
the signs of two output columns. These operations cover all
signed seed choices and preserve the squared grids.

## The centre-column conic

Write the middle row as (a,1,b). The unit second column u has
to satisfy a·u₁+u₂+b·u₃=1. (Coordinates in this section are
one-based.) For [s:t] in P¹(Q) put

    h = as + bt, D = s² + t² + h²
    U = (2hs, D−2h², 2ht), u = U/D.

Here D>0. The pole e₂ occurs at the tangent direction [b:−a].
For any u other than e₂, take (s,t)=(u₁,u₃). The plane gives
h=1−u₂, and the sphere equation gives D=2h and U=D·u.
Thus the two projective charts cover all directions. The
column norm condition is the homogeneous quartic

    F(s,t) = Σᵢ (Aᵢ·U)² − 3D² = 0.

If the seed already has second-column sum 3, set G=AᵀA and
d=(s,−h,t). Substituting U=De₂+2hd gives the known linear factor
via F=4h(D·e₂ᵀGd+h·dᵀGd). The remaining cubic determines
whether there are directions besides the pole.

For each seed and sign mask the exact test factors F(1,t) over Q,
retaining every linear factor and its corresponding rational
root, and separately checks F(0,1). Equal direction vectors
are counted once per mask. Multiplicities are in the logs.
The run checks whether the quartic is identically zero before
attempting to enumerate roots.

## Remaining columns and diagonals

Let H be the reflection with normal e₂−u when u differs from e₂.
Then H sends e₂ to u. Take v₀=He₁ (or e₁ at the pole), and
w₀=v₀×u. This gives a rational positively oriented orthonormal
frame (v₀,u,w₀). Every oriented completion has the form

    v = c v₀ + s w₀,   w = −s v₀ + c w₀,
    c = (p²−q²)/(p²+q²),   s = 2pq/(p²+q²).

The circle chart includes the parameter [0:1]. After clearing
the square denominator, the first column and both diagonals
give homogeneous quartics. The third column follows from
the total sum of the three rows and the first two columns.
The gcd of the three affine polynomials gives their common
finite roots. The second chart checks the three values at
[0:1] directly. A zero polynomial imposes no restriction in
the gcd. If all three were zero, a nonzero field and each
nonzero pairwise difference could forbid at most four affine
parameters. A field or difference vanishing identically would
give a forced zero or repeated entry.

## Exact range

| Seed | Sign masks | Masks with a rational middle direction | Middle directions per surviving mask | Masks with any rational equal-column frame |
| --- | ---: | ---: | --- | ---: |
| Bremner splice | 16 | 16 | {e₂}, at [41:−1] | 0 |
| Balanced | 16 | 16 | {e₂}, at [79:−47] | 0 |
| Secants | 16 | 0 | ∅ | 0 |
| Infinity | 16 | 4 | {(0,−1848/6073,5785/6073)}, at [0:1] | 0 |

All four seeds themselves have nine positive, distinct square
values. At the pole the two balanced seeds give four equal
lines. Infinity exercises genuine non-pole completions in
masks 0, 1, 4 and 5. There are 36 middle-column directions
counted with sign-mask multiplicity. All 36 first-column
quartics have no rational projective root. The simultaneous
tests with both diagonals have no root either. No middle-column quartic or
joint frame condition vanished identically.
These statements concern the entire rational projective line
in each chart and use no rotation height bound.

Each candidate satisfying the line equations is checked
for nine positive distinct values. The code clears all
root denominators together, removes the common divisor of
the integer roots, and recomputes all eight integer line sums
before reporting a full grid.

As a separate construction, the six-line seed join chose the
middle-row and middle-column opposite pairs independently. It
used primitive Euclid parameters 2≤m≤8, 1≤n<m, with opposite
parity and gcd 1. The offsets 24/25, 5544/7225 and 120/169 were
skipped. For each second-column pair, the outer rows start with
complementary end pairs of the form (other square root, 1).
The join used the identity and both signs of the sine for
primitive Euclid rotations with 2≤m≤16 and 1≤n<m, trying both
orders of the end pair. It matched the first-column sum exactly.
The 13 centre pairs and 111 rotation choices gave 30 ordered
six-line matches after deduplicating each circle list. Every
match had repeated entries, so this join supplied no additional
seed with nine positive distinct values.

[Exact search](../evidence/WitnessSphereRows.py) · [Bremner splice](../evidence/WitnessSphereRowsBremner.log)
· [Balanced](../evidence/WitnessSphereRowsBalanced.log) · [Secants](../evidence/WitnessSphereRowsSecants.log)
· [Infinity](../evidence/WitnessSphereRowsInfinity.log) · [Six-line seed join](../evidence/WitnessSphereRowsPlanted.log)

## Kernel certificate

Lean verifies the conic parametrization and its coverage,
including the pole. For the all-positive Bremner splice
the middle-column quartic is a nonzero multiple of

    (s+41t)(758061924t³−3129427567st²−763577280s²t−991646064s³).

The cubic has no projective zero modulo 11. Clearing a
rational parameter to a coprime integral pair excludes its
rational zeros. The surviving linear factor gives only e₂.
At that pole put Δ = (first column sum of squares) − 3 and
M = Σᵢ Aᵢ₁Aᵢ₃. Any unit (c,s) giving the first-column sum 3
has Δ(c²−s²)+2Mcs=0 and therefore Δ²+M² is a rational square.
Lean checks that it is nonsquare for this seed, so no frame
exists. The remaining seeds and sign masks are covered by
the separate exact factorization and gcd runs.
[Lean](../lean/MagicSquareResearch/WitnessSphereRows.lean) · [Axiom audit](../evidence/WitnessSphereRowsLean.log)
