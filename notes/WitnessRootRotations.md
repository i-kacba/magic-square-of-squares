
# Common rational rotations of square roots

Two seven-line seeds were tested for MagicSquares.exists_magic_square_squares
by right-multiplying a root matrix by a common rational rotation. The complete
rational family of each seed fails. Seven equal lines is attained by the
identity rotation for each seed.

## Inputs and equations

The roots are listed in row order.

| Seed | Root rows | Shared sum S | Remaining antidiagonal |
| --- | --- | ---: | ---: |
| Elliptic, doubled horizontal secant on E₂₁₀ | (2319826, 5079619, 1131359), (3879709, 2579761, 3279754), (3468481, 79994, 4519661) | 32464095042318 | 19965500451363 |
| RankThree, Johnstone–Spearman sections at t = 1/2 | (584595, 885082, 263151), (361174, 629055, 817443), (849807, 123651, 675950) | 1194369909550 | 1187130579075 |

The inputs come from [WitnessElliptic.md](WitnessElliptic.md) and
[WitnessRankThree.md](WitnessRankThree.md). The exact control checks nine
positive and distinct squared entries, three rows, three columns and the main
diagonal at S, and the remaining sum as shown.

For a nonzero quaternion (w,x,y,z), set N = w²+x²+y²+z². The rotation is T/N,
where T has rows

    (w²+x²−y²−z², 2(xy−wz),      2(xz+wy))
    (2(xy+wz),     w²−x²+y²−z²,   2(yz−wx))
    (2(xz−wy),     2(yz+wx),       w²−x²−y²+z²).

With C = AT, define gⱼ as the squared norm of column j of C. The four
homogeneous quartics are g₀−g₁, g₁−g₂, and the two squared diagonal sums
minus SN². The rows of C all have squared norm SN², so the two column
equalities force all three column sums to be SN² over the rationals. A
nonzero rational quaternion can be scaled to a primitive integral one.
These quaternions cover SO₃(Q). Away from the eigenvalue −1, the Cayley
transform (R−I)(R+I)⁻¹ is rational and skew-symmetric, giving the quaternion
with w=1. In the half-turn case, a nonzero rational +1 eigenvector is the
axis and gives the quaternion with w=0.

## Exact obstruction

The middle row, middle column and two diagonals cover each outer entry once
and the centre four times. Comparing their sum with the sum of the three
rows yields 3·(centre entry) = S. Every rational orthogonal right
multiplication preserves S and every rotated entry is a rational square.
Thus S/3 has to be a rational square.

For Elliptic, S/3 = 10821365014106 is an integer congruent to 3 modulo 7.
An integer that is a rational square is an integer square. For RankThree,
S/3 = 1194369909550/3 is reduced and has 3-adic valuation −1. Both fail.
This obstruction applies to every independent assignment of signs to the
nine roots. It also excludes any rational root matrix with those same row
norms, even without the common rotation constraint.

## Independent modular search

The sieve fixes the signs in the first row and first column and runs all 16
choices for the four remaining signs, separately for both seeds. Left
multiplication by a row-sign diagonal matrix disappears upon squaring.
Input column signs can be absorbed into the rotation, with a global minus
sign if needed to restore determinant +1. This covers all signs without
requiring an extra grid symmetry.

The sieve tests every projective class over each prime in the table for each
sign mask still active. The four disjoint charts have the coordinates
preceding their pivot zero, the pivot 1, and all later coordinates free.
The tests compare each column and both diagonals separately to SN².
All classes with N = 0 modulo p are included. A primitive integral
quaternion has a nonzero reduction at every prime.

| p | Classes per mask | Elliptic masks tested → remaining | RankThree masks tested → remaining |
| ---: | ---: | ---: | ---: |
| 2 | 15 | 16 → 16 | 16 → 16 |
| 3 | 40 | 16 → 16 | 16 → 16 |
| 5 | 156 | 16 → 16 | 16 → 16 |
| 7 | 400 | 16 → 0 | 16 → 16 |
| 11 | 1464 | 0 → 0 | 16 → 16 |
| 13 | 2380 | 0 → 0 | 16 → 16 |
| 17 | 5220 | 0 → 0 | 16 → 10 |
| 19 | 7240 | 0 → 0 | 10 → 0 |

All RankThree survivors at 17 are isotropic there. The ten remaining masks
are eliminated by 19 with all charts included. The exhaustive local
obstructions and the exact centre condition both cover unbounded quaternion
height, so no finite-height rational grid scan was needed.

[WitnessRootRotations.py](../evidence/WitnessRootRotations.py) implements the sieve and
[WitnessRootRotationsSieve.log](../evidence/WitnessRootRotationsSieve.log) records the
total and isotropic counts per mask. Each count pair is total survivors /
isotropic survivors.
[WitnessRootRotations.lean](../lean/MagicSquareResearch/WitnessRootRotations.lean) certifies the norm and
determinant identities, the four-test equivalence, the seven-line controls
and the centre obstruction for both seeds and arbitrary signs. The Lean
proof of exclusion uses the centre condition. The modular enumeration
remains a separate exact computation.
