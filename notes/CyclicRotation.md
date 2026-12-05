# Four powers of one rational phase under a common rotation

Let `u = c + is` be a rational point on the unit circle. Choose four distinct integer exponents and rotate the four powers of `u` together. Their imaginary coordinates cannot realize the four distinct absolute offsets of a magic square after any choice of signs or ordering. This holds for every nonzero rational linear projection. The kernel statement uses sorted nonnegative exponents. A shared shift of the exponents multiplies the four points by the same unit and can be absorbed into the projection.

For an opposite pair at center `e²`, write `r₊² = e² + d` and `r₋² = e² − d`. The identity `(r₊r₋)² + d² = e⁴` gives a rational circle point with imaginary part `d/e²`. The four signed offsets in a full grid can be ordered as `A, B, C, D` with `A+B−C = A−B−D = 0`. [Opposite-pair encoding](WitnessRotation.md)

## Determinant of the two equations

The columns of the two equations are `(1,1)`, `(1,−1)`, `(−1,0)`, `(0,−1)`. The determinant of any two distinct columns is ±1 or ±2, including after column sign changes. If a nonzero projection annihilates both vector errors, their determinant is zero. Its expansion sums six terms. Each term is the signed column determinant times `Im(u^(nⱼ−nᵢ))` for a pair `i < j`. The largest exponent difference occurs just once, with a coefficient dividing 2.

For `s ≠ 0` the imaginary part of `u^(m+1)` divided by `s` equals `Sₘ(2c)`, the monic integral Chebyshev polynomial in this normalization. Thus `2c` is a root of an integer polynomial with leading coefficient dividing 2. Multiplying a root by the leading coefficient makes it integral, so `4c` is an integer. Now `(4s)² = 16 − (4c)²` is integral. A rational square root of an integer is an integer. The integer solutions of `x²+y²=16` all lie on the axes. Powers of an axial generator give at most two absolute values under a fixed projection. The grid requires four.

Configurations involving several independent relative rotations remain open. The earlier finite three-phase experiment excludes an additive relation between three offsets on its stated parameter range. The four-phase theorem above uses both layout equations. [Three-phase certificate](../lean/MagicSquareResearch/WitnessRotationGap.lean)

The kernel checked the polynomial obstruction, the determinant expansion under all signed assignments, and the implication from the exact upstream declaration. [Powers](../lean/MagicSquareResearch/Cyclic.lean) · [Common projection](../lean/MagicSquareResearch/CyclicRotation.lean) · [Grid implication](../lean/MagicSquareResearch/CyclicGrid.lean) · [Powers audit](../evidence/logs/Cyclic.log) · [Projection audit](../evidence/logs/CyclicRotation.log) · [Grid audit](../evidence/logs/CyclicGrid.log)
