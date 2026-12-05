# Center-first construction on a genus-one fiber

Fix a positive parameter `x≠1` with `s²=1+x²`. The construction
forces the center `C=2(1+x²)(z²+x²)` and one slope square by taking

```text
u² = z²+1                  2r² = z²+x².
```

The center root is `2sr`. The projective curve obtained by
adjoining both square roots to `ℚ(z)` is a degree-four cover.
Over the algebraic closure its four branch values are `±i,±ix`,
each with inertia order two. Thus it has genus one. The point
`(z,u,r)=(x,s,x)` is rational and has a repeated-cell axis in
the magic grid. [Arithmetic](../lean/MagicSquareResearch/WitnessCenterFirst.lean)

## Reversible group description

Map the two quadrics to the full 2-torsion curve by

```text
E: Y² = T(T+2)(T+2x²)
T = 2z²                     Y = 4zur.
```

At `z=x` this gives `P=(2x²,4x²s)`. The Kummer triple of `P`
is `([2],[2],[1])`. On the nonbranch locus the standard split
2-descent character has kernel `2E(ℚ)`. Hence the rational points
admitting the required three square roots are exactly the coset
`P+2E(ℚ)` there. To recover the quadric point take roots of
`T/2`, `(T+2)/2`, and `(T+2x²)/4` to obtain `z,u,r`, then fix
one sign to make `Y=4zur`. This reverses the construction up to
sign choices, which preserve the square tests up to exchange of
the two tests with `±D`. [Kernel identities](../lean/MagicSquareResearch/WitnessCenterFirst.lean) · [Split descent](https://doi.org/10.1007/978-0-387-09494-6)

For a primitive triangle `(A,B,H)` with `x=A/B`, scale `T,Y`
by `B²,B³`. The integral model and seed are

```text
Y² = T(T+2A²)(T+2B²)         P = (2A²,4A²H).
```

The doubling abscissa is `(B²−A²)²/(4H²)`. For even `A` and
odd `B,H` it has 2-adic valuation −2. On the integral short
model the abscissa `9T+3a`, with `a=2(A²+B²)`, remains
nonintegral. Lutz–Nagell shows `P` has infinite order. In
particular all positive odd multiples give distinct abscissae,
and the recovered `z` have unbounded primitive slope hypotenuse.
Signs and the repeated axis at `z=x` are handled by taking
positive `z` and omitting the seed. [Doubling certificate](../lean/MagicSquareResearch/WitnessCenterFirst.lean)

## Remaining tests

For `x,z>0`, `x≠1`, `z≠x`, take `y=(z+x)/(z-x)` in the
coupled-abscissa criterion. The two imposed squares give the
center and one corner. The four edges are automatic. The final
three tests are `z²+x⁴` and `C±D`, where `D=8x²z`. Squarehood
is checked over the rationals, and the recovered grid is checked
for positivity and distinctness. [Criterion](../lean/MagicSquareResearch/CoupledAbscissa.lean)

For `v₂(x)≥2` the entire center-first fiber passes these three
remaining tests over `ℚ₂`. From `2(z²+x²)=4r²`, unequal
valuations of `z` and `x` would make the left side have odd
valuation. Thus `w=z/x` is a unit. The value
`(z²+x⁴)/x²=w²+x²` is 1 modulo 8. Also `C/(4x²)` is a square
unit, since it is `(1+x²)(1+w²)/2`. Its shifts by `±D/(4x²)=±2z`
stay 1 modulo 8. This proof applies to each of the selected
slopes, independently of the elliptic orbit used.

## Exact orbit and closest grid

The three fixed parameters are `52/165`, `88/105`, and `60/221`.
On each curve the tested range is the eleven positive odd
multiples `3P,5P,…,23P`. The opposite signs give the same recovered
absolute `z`. Every one of the 33 representatives recovers a
positive, noncolliding grid and has primitive slope hypotenuse
`h(z)>2²⁰`. The reserved triangle `(161,240,289)` is excluded in
either grid parameter, allowing exchanged legs. All 33 points
fail the three remaining global square tests individually.
[Replay](../evidence/witness/center_first.py) · [Exact run](../evidence/witness/center_first.log)

The smallest primitive slope hypotenuse among the tied six-square
grids comes from `3P` at `x=88/105`. The exact parameters are

```text
z = 144730153832 / 120961273335
y = 1398336483 / 246324356
h(z) = 188622498857.
```

Its integer board is

```text
35578447075058966306449   5085447114854445004561  72852178187424154664665
75112421904811043683441  37838690792445855325225    564959680080666967009
 2825203397467555985785  70591934470037265645889  40098934509832744344001
```

All eight lines sum to `113516072377337565975675`. The six square
roots, in row order over square entries, are `188622498857`,
`71312320919`, `274066455271`, `194521697485`, `23768880497`, and
`265691427167`. The missing cells are the `M+D` corner in the
first row and the two outside cells of the last row. The three
remaining values are all local squares at `2,3,11,19,23` for
this control. The kernel checks the exact third multiple,
the coordinate arithmetic, the grid, its square count and all
eight sums. It also checks the remaining rational square tests
on the full finite orbit range.
[Kernel audit](../evidence/witness/center_first_lean.log)
