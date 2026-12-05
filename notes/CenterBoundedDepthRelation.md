# Bounded-depth rank-three relations

`physical_cofactor_certificate` uses the physical exponent matrix of
`CenterRankThree`. For the selected independent prime rows with depths
`k₁, k₂, k₃`, the cleared entries are `idxᵢⱼ − kᵢ`. The signed three-by-three
minors give a nonzero integer vector `c` in the kernel of the full rational
matrix, and its dot product with every cleared row is zero.

The theorem takes the rank upper bound of three. The physical rank theorem
supplies the matching lower bound. This applies to any number of prime
factors in the rank-three branch. The rank-four branch has a trivial kernel.

Every normalized minor has entries in `[-1, 1]`. Interpolation in each
entry reduces its absolute determinant bound to the signed vertices,
where the bound is four. Scaling back multiplies each minor by `k₁k₂k₃`,
so `|cⱼ| ≤ 4k₁k₂k₃`. The search bound is `4K³` when all depths are at most
`K`, and four when the center root `e` is squarefree. [Lean proof](../lean/MagicSquareResearch/CenterBoundedDepthRelation.lean)

## Squarefree row census

A squarefree row has entries in `{-1, 0, 1}` and at most one zero.
The exact integer replay checks all triples of the 24 row classes modulo
sign. The nonzero cofactor vectors retain their column order and are divided
by their gcd, with the first nonzero coefficient chosen positive. Every
rank-three matrix has a row basis among these triples, and every remaining
row belongs to their span. The replay logs a basis for every projective
vector. [Replay](../evidence/CenterBoundedDepthRelationCensus.py) · [Exact lists](../evidence/logs/CenterBoundedDepthRelationCensus.log)

The full row census gives 552 projective vectors. Column separation up to
sign leaves 540, and requiring four nonzero columns leaves 536. Both filters
are necessary for physical words. Equality up to sign between columns of a
basis persists in the full matrix. A zero column of a basis also persists
and gives `idxᵢⱼ = kᵢ` at every prime in that column. The corresponding
Gaussian word is real and its offset vanishes.

The 536 vectors have the following sorted absolute coefficient profiles
`(0,1,1,1)`, `(0,1,1,2)`, `(1,1,1,1)`, `(1,1,1,2)`, `(1,1,2,2)`,
`(1,1,2,3)`, `(1,2,2,3)`, and `(1,2,3,4)`. The last profile occurs already
for the rows `(1,-1,-1,1)`, `(1,0,1,-1)`, and `(1,1,-1,0)`, with primitive
relation `(1,2,3,4)`. These are candidate relations from the row restrictions
and column tests. Realization by a primitive grid remains an additional condition.
