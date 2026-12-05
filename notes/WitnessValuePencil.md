
# Value pencils through seven-square endpoints

The common starting board is Bremner's seven-square board. For
each endpoint pair use the nine affine forms
`Fᵢ(t)=Pᵢ+t(Qᵢ−Pᵢ)`, with marked parameters 0 and 1. Each end
has the center `180625=425²), so every line sum is 541875.
The three directions are as follows.

| Pencil | Second endpoint | Common square slots |
| --- | --- | --- |
| Turn | Bremner rotated clockwise by 90°, seven squares | 0, 2, 4, 5, 7 |
| Mixed | Quadratic-map control scaled by `(17/13)²`, five squares | 0, 2, 4, 6 |
| Flip | Bremner reflected by reversing the rows, seven squares | 0, 1, 4, 5, 6, 7 |

Slots are numbered 0 through 8 in row-major order. If `A,B`
are the two signed top-corner offsets, the other opposite pairs
use `A+B,A−B`. The two endpoint vectors `(A,B)` on each pencil
have nonzero determinant. The corresponding determinant for
the edge offsets is −2 times that determinant. This checks that
the corner and edge ratios vary along the pencils. Both corner
values vary and the center is constant. The zero-difference
fields on Flip are numbered 3, 4 and 5.

All three slopes lie outside the four earlier exceptional
Bremner-pencil slopes that could force six squares in genus one.
The double-seed experiment excluded all lines through Bremner
or its dihedral images. The present common-anchor change of
coordinates is applied to linear **value** forms in these excluded
lines. [Bremner pencil](WitnessBremnerPencil.md) · [Double seed](WitnessDoubleSeed.md) · [Mixed endpoint](../lean/MagicSquareResearch/WitnessQuadraticMap.lean) · [Replay](../evidence/WitnessValuePencil.py)

## Conic and elliptic lifts

For a common square slot `a` and varying ratio `r=Fⱼ/Fₐ`, write
each normalized value as `Fᵢ/Fₐ=αᵢ+βᵢr). The coefficients
come from the two-by-two determinant of the affine forms for
`Fₐ,Fⱼ`. Solve the fractional-linear equation for `t) after
recovering `r`. Positivity requires `Fₐ>0` and all nine raw
values positive. Dividing by `Fₐ` makes the anchor 1. We then
test every normalized field separately. In the center chart
this division is by a rational square.

For two specified ratios, put `r=x²` and use the conic
`y²=α+βx²`. A third specified ratio adds a second quadric.
The projective intersection is smooth of genus one when the
three nonconstant forms have distinct zeros. In coordinates
`(z,x,y,w)` the column pairs of the equations
`y²=α z²+β x²`, `w²=γ z²+δ x²` are pairwise independent
under these conditions. A rank-deficient Jacobian would have
at most one nonzero coordinate, which the equations forbid.

In the cubic projection put `K=β₁β₂β₃`, `X=Kr` and
`Y=K R₁R₂R₃` for the three square roots. The split model is

```text
Y² = ∏ (X + K αᵢ/βᵢ).
```

Multiplying the abscissa and ordinate by `D²,D³`, with `D`
the least common denominator of the offsets, gives integral
Weierstrass coefficients. The split Kummer classes of the two
marked points agree, because each factor differs from a square
by the same fixed factor at the two ends. An odd sum of the
two scalar coefficients stays in that class. PARI/GP performs
the exact group arithmetic and checks point orders.

For the conic search, take the line through the positive
roots at the first endpoint. Let `m₀` be the secant slope to
a signed second endpoint and `m₁` its tangent slope. Given
integer weights `(p,q)`, choose slope `(pm₀+qm₁)/(p+q)`.
The second point on the resulting line follows from

```text
x' = x + 2(βx−my)/(m²−β),   y' = y+m(x'−x).
```

The exact weights are `(1,1),(1,−2),(2,−1),(2,1),(1,2),(3,1),
(1,3),(3,−1),(1,−3)`. Each admitted pair uses all four relative
signs at the second endpoint. The exact elliptic combinations
are `2P±Q, P±2Q, 3P, 3Q, 3P±2Q, 2P±3Q, 4P±Q, P±4Q`.

## Finite experimental results

| Pencil and cover | Models | Group or conic candidates | Positive distinct boards after deduplication | Most squares |
| --- | ---: | ---: | ---: | ---: |
| Turn, center cubic | 4 | 56 | 43 | 4 |
| Turn, varying anchor cubic | 4 | 56 | 56 | 4 |
| Turn, conic | 30 | 1080 | 722 | 3 |
| Mixed, center cubic | 1 | 14 | 9 | 4 |
| Mixed, conic | 12 | 432 | 249 | 3 |
| Flip, center cubic | 4 | 56 | 28 | 5 |

For the varying-anchor cubic on Turn, each of the four common
**noncentral** fields serves once as the denominator, and the
other three are tested by the cubic. This forces all four
noncentral squares at the chosen scale. Mixed has only three
common noncentral fields, so no such model applies. The conic
pass takes every common anchor and every pair of other common
fields. Degenerate triples are excluded by zero slope or
coincident zero. On Flip, 28 outputs duplicate a dihedral
board already found in that pass. Counts are per pass. The
positive distinct boards omit the endpoint orbits. [Turn lifts](../evidence/WitnessValuePencilTurnanchor.log) · [Mixed lifts](../evidence/WitnessValuePencilMixedelliptic.log) · [Flip lifts](../evidence/WitnessValuePencilFlipelliptic.log)

## All-height exclusion on the three pencils

Suppose all fields on a pencil are rational squares after a
nonzero common rational scaling. Write the parameter in lowest
terms as `t=u/v` and clear all fixed coefficient denominators.
For the resulting integer linear forms `Lᵢ(u,v)`, each
product `Lᵢ Lⱼ` is a rational square and hence an integer
square. Therefore the reductions of all products must be
squares at any modulus. For a prime, a primitive parameter
pair reduces to either chart `(r,1)` or `(1,0)` after unit
scaling. This includes parameters with prime-divisible
denominator.

* **Turn, modulo 23.** None of the 24 projective residues
  passes all pair tests. The largest subsets with square pair
  products have sizes 5, 6, 7 and 8 at 11, 8, 3 and 2 residues,
  respectively. [Exact residues](../evidence/WitnessValuePencilTurnLocal.log)
* **Mixed, modulo 29.** The 30 projective residues have maximum
  sizes 5, 6 and 7 at 14, 11 and 5 residues, respectively.
  This even excludes eight common-scale squares. [Exact residues](../evidence/WitnessValuePencilMixedLocal.log)
* **Flip.** Slot 3 is the constant nonsquare 360721. Since the
  center is the nonzero square 180625, any scale making the
  center a square is itself a square. Thus slot 3 rules out 9/9
  at every parameter.

Lean checks the integral coefficient arrays against the
endpoints, the two projective charts at each obstructing prime,
and the implication from scaled rational squares to the modular
pair tests. It also checks the fixed-cell obstruction on Flip.
The stronger seven-slot bound on Mixed comes from the exact
subset census in the modular replay. The global conclusions use
these arithmetic certificates. PARI/GP supplies the group
arithmetic and point orders in the finite searches.
[Lean audit](../evidence/WitnessValuePencilLean.log)

## Exact five-square output

On Flip use center anchor and slots `(0,1,7)` in the cubic.
The offsets after scaling are `(0,130692663750,191101250)`.
The marked points are

```text
P = (−100520702500, −17443919396687500)
Q = ( −30363062500,  −9587140687187500).
```

The abscissa of `P+2Q` gives
`t=17947843638465/12638431632974`. After division by the
center all nine cells are positive and distinct, and the
eight line sums are 3. The square roots in slots 0, 1, 4, 5, 7
are respectively

```text
33343393/403804825, 33502087/23753225, 1, 23/425, 2457959/23753225.
```

Lean checks this exact abscissa calculation and each of the
nine square tests. This five-square output is the smallest
parameter height among the tied outputs in the specified
Flip pass. [Exact construction](../lean/MagicSquareResearch/WitnessValuePencil.lean) · [Group and grid results](../evidence/WitnessValuePencilFlipelliptic.log)
