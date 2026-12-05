# The B cover at 5544/7225

`MagicSquareRank5544.no_primitive_classB` proves that the following two equations have no integral solution with `t ≠ 0` and `IsCoprime u t`, where `z = (u,v,w)`.

```text
9997 u² = 44516641 v² + 2175183219209 t²
9997 u² =     4453 w² + 58081025406250 t².
```

The integral chart requires `t ≠ 0`, `IsCoprime u t` and three nonzero root coordinates. The theorem allows either sign of `t` and arbitrary integers `v,w`. Coprimality makes `(t,u)` primitive at every prime. The partner is the original A triple `(85, −671, −57035)`; the three B tangent forms and their nonvanishing are those of the reverse pairing. [Integral chart](../lean/MagicSquareResearch/Rank5544BridgeTriples.lean) · [Reverse pairing](../lean/MagicSquareResearch/Rank5544BridgePairing.lean)

| Place | Product | Argument |
|---|---:|---|
| 2 | +1 | Parities of the first and third tangent valuations |
| 5 | −1 | Primitive residues, tangent switching |
| 7 | +1 | Square units |
| 11 | +1 | Unit first root coordinate, tangent switching |
| 13 | −1 | Existing ramified-conic parity argument |
| 17 | −1 | Primitive residues, tangent switching |
| 41 | +1 | Mixed square-unit and good-conic factors |
| 61 | −1 | Content of the first conic and the two remaining tangent forms |
| 73 | +1 | Same reduction as at 61 |
| 113, 769 | +1 | Square units |
| Other primes | +1 | Even valuations on primitive unit conics |
| Real | −1 | The second and third tangents have opposite signs |

At 11, if `11 ∣ u`, the first equation modulo 11 gives `11 ∣ v`. Both squares are then divisible by 121. The coefficient of `t²` has 11-adic valuation one, so `11 ∣ t`, contradicting coprimality. At 5 and 17 the ordinary primitive condition on `(t,u)` suffices. For each of these three primes the proof enumerates the solutions of both equations over the residue field and evaluates the three symbols. When a tangent vanishes modulo the prime, its reflected tangent gives the symbol through an exact square identity. [Small primes](../lean/MagicSquareResearch/Rank5544ClassBSmall.lean) · [Reflection and evaluation](../lean/MagicSquareResearch/Rank5544PlacesSwitch.lean)

The first conic has content `4453 = 61 × 73`. Its primitive coefficient vector is `(−12554646797, 9997, −1)`. At either prime the two points of this conic are primitive, so its primitive polar has even valuation. The symbol of the original tangent therefore equals the symbol of `(4453,85)`. For the other two conics the terms containing `v` or `w` vanish modulo the prime, including in the reflected tangents. The remaining test enumerates `(t,u) ≠ (0,0)` with `9997u² = 2175183219209t²` in the residue field. [Content and local products](../lean/MagicSquareResearch/Rank5544ClassBLarge.lean)

Exactly four finite products are negative. Their product is +1, whereas the real product is −1. Applying rational Hilbert reciprocity separately to the three nonzero pairs gives the contradiction. The corollary `MagicSquareRank5544.no_global_classB : ¬ GlobalPoint classB` supplies the B input to `rankInput_of_three`. [Class B conclusion](../lean/MagicSquareResearch/Rank5544ClassB.lean) · [Finite product](../lean/MagicSquareResearch/Rank5544PlacesReciprocity.lean) · [Rational reciprocity](../lean/MagicSquareResearch/HilbertReciprocity.lean)

The independent finite check counted 40, 440 and 544 admissible residue tuples at 5, 11 and 17 respectively, and 120 and 144 admissible pairs at 61 and 73. The Lean proofs calculate the signs within the kernel. [Residue counts](../evidence/logs/Rank5544ClassBResidues.log) · [Small-prime audit](../evidence/logs/Rank5544ClassBSmall.log) · [Large-prime audit](../evidence/logs/Rank5544ClassBLarge.log) · [Final audit](../evidence/logs/Rank5544ClassB.log)

The final axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. [Compiler and source revision](../evidence/logs/Rank5544ClassBVersion.log) · [SHA-256 manifest](../evidence/logs/Rank5544ClassBSHA256.txt)

