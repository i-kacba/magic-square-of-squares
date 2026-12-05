
# Fractional-linear graphs between the corner circles

For a projective point `(p:q)`, set

```text
D(p,q) = p²+q²
N(p,q) = 4pq(q²−p²)
A(p,q) = N(p,q)/D(p,q)².
```

The two rational roots are `(q²−p²±2pq)/D(p,q)`.
Their squares are `1±A(p,q)`. For the two corners use
`(p:q)` and `(r:s)=(ap+bq:cp+dq)` with `ad−bc≠0`.
Write the two offsets as `A,B). The center and both pairs
of opposite corners supply five squares identically. The four
edge values are `1±A±B`, with independent signs. This gives
the standard centered grid with all eight sums equal to 3.
The projective notation includes the pole of the graph and
the parameter at infinity. [Lean construction](../lean/MagicSquareResearch/WitnessPairedCircleGraph.lean)

The previous slope-pair experiment groups Pythagorean leg ratios
by a common square class. The relative-phase experiment prescribes
three powers of the same unit up to rotation. Here the two corner
parameters are joined directly and the four edge tests are free.
The eight pole-preserving controls use two circle points at a
fixed relative angle, with no prescribed third phase. Earlier
coupled seed conics interpolate the two parameters affinely
after choosing signed charts. The new non-isometric graphs
exclude every graph affine after any signed-permutation chart
change. [Slope pairs](WitnessSlopePairs.md) · [Relative phases](WitnessRotation.md) · [Earlier affine graphs](WitnessCoupledSeedConics.md)

## Anchors and graphs

From the prior catalogues of 46 pencil boards, 52 conic boards
and the Bremner board, take every pair of complete opposite
square pairs as corner axes. Keep the positive distinct layouts
having another square. Five layouts survived. Add anchors by
fixing one circle parameter in the following list.

```text
1/6, 1/7, 1/8, 1/9, 1/10, 1/12, 1/14, 1/17,
1/20, 1/24, 1/32, 2/17, 2/19, 3/23, 3/29
```

For each of the two signs of the fixed offset, osculate the root
of `(1±A)(1+x²)²+4x(1−x²)` at `x=0` by a quadratic.
The residual linear factor, when present, gives another square.
Apply absolute values, sort the corner offsets, recover the
positive-root circle parameters and require positivity and
distinctness. In both sources omit any anchor containing
`24/25, 5544/7225, 2184/7225` or `120/169` as a corner
magnitude. There are 19 distinct anchors in the resulting pool.
The eight chosen by minimum maximum parameter height, then
lexicographic order, are all from the quartic construction
and have six squares each. [Plan and matrices](../evidence/WitnessPairedCircleGraphPlan.log)

1. Interpolate every three-element subset of the eight selected
   anchors. The equations are the exact incidence rows
   `(t,1,−tu,−u)` on `(a,b,c,d)`. There are 56 maps.
2. At each anchor choose its square edge `1+eA+fB`, and
   the next anchor cyclically. Set the derivative of that edge
   along the graph to zero at the first anchor. The constraint is
   `L'(t)=−e A'(t)/(f A'(u))`. There are eight maps.
3. At each anchor select the pole-preserving rotation
   `L(t)=(t+k)/(1−kt)` with `k=(u−t)/(1+tu)`. These
   are eight further maps.

Matrices are normalized to primitive integers. The replay
compares pre- and post-compositions by the eight sign and pair
permutations, as well as inversion for exchanging the two axes.
All 72 proposals survive the nonsingularity and duplicate checks.
None is induced by a sign or permutation of one opposite pair.
[Exact implementation](../evidence/WitnessPairedCircleGraph.py) · [Incidence and derivative controls](../lean/MagicSquareResearch/WitnessPairedCircleGraph.lean)

## Edge covers and repeated zeros

Multiply the edge values by the square
`D(p,q)² D(r,s)²`. This gives the homogeneous octics

```text
D(p,q)² D(r,s)² + e N(p,q) D(r,s)² + f N(r,s) D(p,q)².
```

For primitive integer representatives of both circle parameters,
each `D²` is 1 modulo 3 and each `N` is 0. Hence none of the
edge values has a rational zero. This rules out creating a
multiple zero at a rational contact parameter. The stationary
anchor maps above use a nonzero square at the contact.

Remove all even-multiplicity factors over Q. All four radicands
have square-free degree 8 on each of the 64 non-isometric graphs.
For the eight rotations we have `D(r,s)=(a²+b²)D(p,q)`.
The octic numerator thus contains `D(p,q)²`, with double zeros
at `±i`. Removing it leaves a square-free quartic in every
edge test. The individual square covers have genus 3 and 1,
respectively. [Degree and scan logs](../evidence/WitnessPairedCircleGraphScan56.log)

We also checked the complete one-parameter family through
the first two selected anchors `(t₀,u₀)`, `(t₁,u₁)`:

```text
u(t) = [u₀(t−t₁)−λ u₁(t−t₀)] / [(t−t₁)−λ(t−t₀)].
```

For each of the four octics, PARI/GP factors its discriminant
in `λ` over Q. All four discriminants have degree 44, with
irreducible factors of degrees `1,2,2,24` and multiplicities
`12,2,2,1`. The unique rational zero is `λ=0`.
Both `λ=0` and the member at `λ=∞` have determinant zero.
Thus no nonsingular rational member of this two-anchor family
has a repeated edge zero. This statement concerns the four
square covers. [First two discriminants](../evidence/WitnessPairedCircleGraphDiscriminant0.log) · [Other two discriminants](../evidence/WitnessPairedCircleGraphDiscriminant2.log)

## Exact range and output

For each retained matrix test all primitive integer pairs with
`|p|≤24` and `1≤q≤24`, together with `(1,0)`. This gives
720 parameters per graph. For every reduced edge polynomial
also take the square-root Taylor polynomial of degree half the
square-free degree, at each of `0,−1,1` and at every one of
the 19 pool anchors incident to the graph. Use a center only
when that edge has a nonzero rational square there. Strip all
powers of the contact factor from the difference and take every
rational root of the residual polynomial. The residual degree
is at most three for octics and one for quartics. Combine these
parameters with the finite box, deduplicating within each graph.

The quartic osculations add 104 parameters. No other osculation
adds a parameter outside the box. In total there are 51,944
parameter occurrences, with 34,145 nonpositive or colliding and
124 in an anchor orbit. The remaining 17,675 occurrences have
positive distinct fields and all eight magic sums. Exactly 54
are six-square outputs, and every such occurrence is on a
rotation graph. These are counts of parameters on graphs.
Dihedral copies can recur. Every other retained occurrence has
five squares. [Batch 0–24](../evidence/WitnessPairedCircleGraphScan0.log) · [Batch 24–48](../evidence/WitnessPairedCircleGraphScan24.log) · [Batch 48–56](../evidence/WitnessPairedCircleGraphScan48.log) · [Batch 56–72](../evidence/WitnessPairedCircleGraphScan56.log)

The six-square control of minimum tested parameter height uses

```text
u = (4234t+437)/(4234−437t),
t = −7714620401177792539265/435241292864124321418.
```

Its sole square edge is `1−A−B`, the top middle cell. For
that edge the quartic `F` and quadratic square-root jet `J`
at `t=1` satisfy `F−J²=(t−1)³R(t)` with linear `R`.
The actual displayed parameter is the zero of `R`.
Lean checks this identity, positivity, pairwise distinctness,
all eight sums and the exact six square slots.
[Exact coefficients and output](../evidence/WitnessPairedCircleGraphControl.log) · [Kernel audit](../evidence/WitnessPairedCircleGraphLean.log)

## Scope of the global checks

For a rotation with cosine `C` and sine `S), write the
mid-phase sine as `m` and put `X=m²`. The two edge
offsets have squares `4C²X` and `4S²(1−X)`. A full board
would therefore require all four values

```text
X, 1−X, 1−4C²X, 1−4S²+4S²X
```

to be rational squares, using the product of each opposite
edge pair. Each triple yields a split cubic, with a common
marked point at `X=S²`. PARI/GP finds infinite order for
that point on all 32 cubics. This proves positive rank for
those quotients and leaves the proposed rank-zero exclusion
unavailable. The recorded search proves the finite result
above. The existence of 9/9 at other rational parameters on
these graphs remains open in this experiment. [Exact point-order audit](../evidence/WitnessPairedCircleGraphRotation.log)
