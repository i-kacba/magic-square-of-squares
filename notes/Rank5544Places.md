# The rank premise at 5544/7225

`MagicSquareRank5544.rankInput5544` proves `MagicSquareCommonAbscissa.RankInput`. The resulting `corner5544_no_box` excludes every rational `Box (5544/7225) v` with `v ≠ 0`. These results close the three-cover gap recorded in the earlier [descent report](Rank5544Bridge.md). [Lean conclusion](../lean/MagicSquareResearch/Rank5544BridgeConclusion.lean) · [Axiom audit](../evidence/logs/Rank5544BridgeConclusion.log)

## Direct tangent obstruction on A and AB

The auxiliary triple is `(77, −1, −77)`. Its product is `77²`. It represents the product of the original B triple with the 2-torsion triple at the middle root. The obstruction uses the three integers as Hilbert-symbol partners. Its proof only needs their explicit values.

Write `e = 2175183219209` and `f = 58081025406250`. Reduction of the covering equations at 11 forces `11 | z₀` on both covers. Set `w = (z₀/11, z₁, z₂)`, divide the roots by 11 and replace the diagonal coefficients `d` with `(11d₀, d₁/11, d₂/11)`. Each auxiliary conic has equation `C₀t² + C₁wⱼ² + C₂wₖ² = 0`. The chosen points on A come from the original A conic points. On AB the points in the original coordinates are `(252,2438879,−27415043)`, `(−12,−209525,−79475)`, and `(12,18491,1681)`. The chart divides the coordinate corresponding to the first root by 11 in each point. A zero tangent would force an explicitly nonsquare integer to be a rational square. [Chart and conic identities](../lean/MagicSquareResearch/Rank5544PlacesChart.lean)

For a primitive global point, the product of the three symbols has the following signs. The partner coordinates are square units at 13, 17, 41, 61, 73, 113 and 769. At every other odd prime outside the original bad set the tangent valuations are even. At infinity the second and third tangents have the same strict sign on both covers. [Good primes](../lean/MagicSquareResearch/Rank5544PlacesChart.lean) · [Real sign](../lean/MagicSquareResearch/Rank5544PlacesPrimitive.lean)

| Cover | 2 | 5 | 7 | 11 | Other finite places | Real place | Product |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | −1 | −1 | +1 | −1 | +1 | +1 | −1 |
| AB | +1 | −1 | +1 | +1 | +1 | +1 | −1 |

At 5 and 11, `t` is a unit. At 7, `w₀` is a unit. At 2, at least one of `t,w₀` is odd. For each odd prime the certificate ranges over the residues of all four coordinates. At 2 it uses modulus 16. Modulus 8 alone admits both signs on each cover. Every accepted residue satisfies both reduced conic equations and the stated primitivity test. [Primitivity](../lean/MagicSquareResearch/Rank5544PlacesPrimitive.lean) · [Finite tests](../lean/MagicSquareResearch/Rank5544PlacesFinite.lean) · [Evaluations](../lean/MagicSquareResearch/Rank5544PlacesTable.lean)

For conic points `u,x` and tangent `L = Σ Cᵢuᵢxᵢ`, reflection in coordinate `j` gives `R = L − 2Cⱼuⱼxⱼ`. Writing `k,l` for the other coordinates, the identity `LR = −CₖCₗ(uₖxₗ−uₗxₖ)²` computes the symbol of `L` from that of `R` and a fixed coefficient. A residue contributes directly when it is a unit at an odd prime or has valuation at most one at 2. At 2 every partner is odd, so its symbol uses the odd part of the tangent only modulo 4. A missing readable coordinate gives a zero sentinel. The nonzero residue product certifies that every factor used in the proof is readable, directly or after reflection. [Switching and soundness](../lean/MagicSquareResearch/Rank5544PlacesSwitch.lean)

The union of the bad primes with the prime factors of the three tangent–partner products gives one finite support on which to apply rational Hilbert reciprocity. Switching and evaluation apply to the coordinates of the hypothetical global point itself. [Support and reciprocity](../lean/MagicSquareResearch/Rank5544PlacesReciprocity.lean) · [Contradiction](../lean/MagicSquareResearch/Rank5544PlacesProduct.lean)

## Closing the rank premise

The B-cover uses the original reverse order of the tangents. Its finite factors are negative at 5, 13, 17 and 61. The other finite factors are positive and the real factor is negative. The resulting `no_global_classB` joins the independent A and AB obstructions in `rankInput_of_three`. [B-cover proof](../lean/MagicSquareResearch/Rank5544ClassB.lean) · [A and AB proofs](../lean/MagicSquareResearch/Rank5544PlacesExclusions.lean) · [Infinite descent and three-cover equivalence](../lean/MagicSquareResearch/Rank5544BridgeTriples.lean)

The proof uses the arithmetic formula in `Corner5544Pairing` and rational Hilbert reciprocity for nonzero integers. Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound` for the rank theorem and its box exclusion. [Reciprocity](../lean/MagicSquareResearch/HilbertReciprocity.lean) · [Reciprocity audit](../evidence/logs/HilbertReciprocity.log) · [Rank audit](../evidence/logs/Rank5544BridgeConclusion.log)

