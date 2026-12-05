# Edge01 divisor classes and 2-descent

The affine ring equivalence in `Edge01SelmerRankModel.lean` takes the exact
43-adic disk model to the monic descent model by `Z = 4620 X` and
`W = 4620² Y`. It transports the rational point ideals and induces an
equivalence of the affine class groups.

The `etaleEvaluation` construction in `Edge01SelmerRankMap.lean` is an
additive homomorphism on
`Edge01Abel.DivisorClass`. Its target is the product of the square-class
groups of ℚ, ℚ(√105), and ℚ(√385), with the latter roots chosen positively.
Every class admits a Mumford chart by the Hermite form on an integral
representative. The principal-relation theorem shows that the product of
the regularized values of any finite zero sum of charts is square in
each factor. The resulting homomorphism kills doubles. Its value at a
linear chart is `Z - θ` off the branch point. At the branch point the
reciprocal of `F′(θ)` represents the same class as `F′(θ)`.

The exact kernel is twice this class group. For a reduced quadratic Mumford chart, the branch-field square roots give a polynomial norm, and normalization chooses the scalar and the sheet over the chart. The divisor of the resulting function gives a half. The proof includes common branch factors. At good primes every representative of the actual evaluation has even valuation in each field. [Exact kernel](../lean/MagicSquareResearch/Edge01SelmerKernel.lean) · [Good-prime image](../lean/MagicSquareResearch/Edge01SelmerImage.lean). The rational factor times the norms of the quadratic factors represents the trivial square class, including at the regularized branch points. [Norm theorem](../lean/MagicSquareResearch/Edge01SelmerImageNorm.lean) · [Arithmetic norm rows](../lean/MagicSquareResearch/Edge01SelmerImageNormRows.lean)

The rational component has seven unique generator coordinates in the matrix order. Its valuation at 17 is always even, leaving at most 64 possible rational components. For the other two components the norms of the nine and ten given generators produce exactly the first seven matrix rows. Applying those rows to each class requires its two quadratic generator representations. At infinity every representative has sign code in the set of four codes 0, 10, 17 and 27. The actual real reducer kills each of them. At 17 the reducer allows 0, 30, 40 and 54. The quadratic valuation and unit-character comparisons on all divisor classes are still needed there. [Six-bit projection](../lean/MagicSquareResearch/Edge01SelmerImageSixBits.lean) · [Coordinates and norm rows](../lean/MagicSquareResearch/Edge01SelmerImageRationalNorm.lean) · [Real place](../lean/MagicSquareResearch/Edge01SelmerImageRealRows.lean) · [Place 17](../lean/MagicSquareResearch/Edge01SelmerImageSeventeenRows.lean)

The remaining image comparison must identify these classes with a subspace of the radical of the five-dimensional Selmer space. The finite computation
`FullTwo.matrix_dimensions` checks the rank 21 of the matrix on 26
columns. The Fisher–Yan computation `finite_symbol_sum` checks the
value 1 of its specified local-symbol sum. The image comparison requires
identifying the actual local images and the Cassels–Tate entry with
these computations, so the two residual coordinates vanish on the
actual image.

The actual image is finite. At each of the three number fields the supported square classes have finitely many possible parity patterns at the bad primes. For a fixed pattern the ideal class of the half-ideal and the units modulo squares give finite fibers. The exact kernel identifies the finite image with $J/2J$. The global duplication and translation bounds and Northcott finiteness then give unconditional finite generation of $J$. [Finite square classes](../lean/MagicSquareResearch/Edge01MordellWeilWeakSupport.lean) · [Height descent](../lean/MagicSquareResearch/Edge01MordellWeilFinite.lean)

The endpoint `Edge01MordellWeil.edge_collision_of_card_le_eight` takes the single numerical hypothesis $\#\delta(J)\le8$. For six squares and $-25<v<25$ it gives $v^2=576$ using the Abel identity for the anchor at 43 and four distinct two-torsion classes. [Endpoint](../lean/MagicSquareResearch/Edge01MordellWeil.lean) · [Audit](../evidence/logs/Edge01MordellWeil.log)
