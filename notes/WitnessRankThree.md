# Doubling the three Johnstone–Spearman sections

Johnstone and Spearman give three independent rational sections for the
congruent-number curves considered here. Write their parameter as `t = u/v`,
with nonzero `u` and `v`, and take `w² = t⁴ + 14t² + 4`. With
`A = u⁴ + 2u²v² + 4v⁴` and `B = u⁴ + 8u²v² + 4v⁴`, the curve parameter
is `c = 6AB` and the three points are

```text
(-36u²v² B, 36uv(u² - 2v²) B²)
(12A²,      36(u⁴ - 4v⁴) A²)
(-36u²v² A, 36uv³ A²w)
```

The rank bound comes from the source. The calculations below concern these
specific sections and do not require a Mordell–Weil rank assumption.
[Johnstone–Spearman, §§1, 3 and Remark 3.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008439500017288)

## Quotient and the last diagonal

Set `q = t² + 4/t²`. Lifting a rational `q` requires three rational squares
`q - 4`, `q + 4`, and `q + 14`. Their signed roots are `t - 2/t`, `t + 2/t`,
and `w/t`. Conversely, given signed roots `a`, `b`, and `d` in that order,
take `t = (b+a)/2` and `w = td`. Since `(b+a)(b-a) = 8`, `t` is nonzero.
Every rational lift has `q > 4` because `q - 4 = (t² - 2)²/t²`.

Normalize `c` and `x` by dividing by `(uv)⁴`, and `y` by dividing by
`(uv)⁶`. This gives the area parameter `6(q+2)(q+8)` and preserves the
arithmetic progression condition on the doubled abscissae. Their common
denominator is `4(q-4)(q+4)(q+14)`, with numerators

```text
N₀ = ((q+2)² + 36)² (q+4)(q+14)
N₁ = (4(q+2)² + (q+8)²)² (q+14)
N₂ = ((q+8)² + 36)² (q²-16)
```

For middle index `i`, the remaining diagonal requires
`3Nᵢ = N₀ + N₁ + N₂`. The three residuals factor as `(q-4) f₀(q)`,
`-2 f₁(q)`, and `f₂(q)`. Their remaining factors have degrees 5, 6,
and 6. The homogeneous forms have only the zero pair modulo 17, 7, and 7,
respectively. A rational zero of one of these factors in lowest terms
would therefore have both numerator and denominator divisible by the
same prime.

The first residual has the single rational zero `q = 4`, where the
denominator vanishes. The other residuals have no rational zeros.
Permuting the three points gives exactly these three choices of middle.
Changing signs of the ordinates leaves all doubled abscissae unchanged.
The obstruction concerns the specified three sections for every admissible
parameter. [Quotient and scale proof](../lean/MagicSquareResearch/WitnessRankThree.lean) · [Projective certificates and source theorem](../lean/MagicSquareResearch/WitnessRankThreeObstruction.lean)

## A lifted point

At `q = 65/4`, the signs `(-7/2, 9/2, 11/2)` give `t = 1/2` and
`w = 11/4`. Taking `(u,v) = (1,2)` gives `E_42486` and the points
`(-13968,-4742136)`, `(63948,-12086172)`, and `(-10512,4220568)`.
The doubled abscissae in that order are `34869025/784`, `944025625/15876`,
and `99700225/1936`.

With the third abscissa in the center, Bremner's construction and a root
scale of 2772 yield the following integer roots.

```text
584595  885082  263151
361174  629055  817443
849807  123651  675950
```

The roots are positive and pairwise distinct. Their squares have common
sum `1194369909550` along the three rows, three columns, and the main
diagonal. The other diagonal sums to `1187130579075`. This specialization
tests whether the three independent sections can give nine distinct
positive squares in a seven-line board. The exact residual certifies the
failure of the eighth line. [Sample theorem](../lean/MagicSquareResearch/WitnessRankThreeObstruction.lean) · [Symbolic experiment](../evidence/witness/rank_three_lift.py) · [Run output](../evidence/witness/rank-three-lift.log)

Lean 4.33.1 checks the rational lift criterion, the three modular
certificates, the source-section obstruction, and the sample. [Quotient axiom audit](../evidence/logs/WitnessRankThree.log) · [Obstruction and sample axiom audit](../evidence/logs/WitnessRankThreeObstruction.log)
