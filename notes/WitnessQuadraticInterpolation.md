# Quadratic interpolation of two grid seeds

Fix the center to 1. For two common noncentral fields with
independent linear parts, let `U(t)` and `V(t)` interpolate
their square roots at the two seeds. At `t=0` use both positive
roots. At `t=1` use all four relative sign choices. Solving
the two linear equations `F_i=U²`, `F_j=V²` gives quadratic
offsets `a(t),b(t)`. The determinant in the basis `1,t,t²`
is nonzero precisely when the two root slopes are nonzero and
the root functions are not proportional. In that case the
homogeneous parametrization gives a smooth conic. The center
and the two interpolated fields are squares throughout it.

If `V=mU+n`, the implicit conic has equation

```text
(F_j − m² F_i − n² M)² = 4 m² n² F_i M.
```

Its primitive six coefficients give an exact key under the
eight signed swaps of `(a,b)`. This checks repeats and
previously classified five-tangent and Bremner four-tangent
conics. [Determinant](../lean/MagicSquareResearch/WitnessQuadraticInterpolation.lean) · [Earlier conics](WitnessTangentConic.md)

## Selection and square classes

The source catalogue has 46 pencil orbits and 52 tangent-conic
orbits. Fix one orientation of the first seed and include every
signed swap of the second. Among the alignments sharing at least
four noncentral squares, take sixteen in each of the three
source-pairing types, ordering first by shared square count,
then by maximum endpoint height, total endpoint height and
lexicographic coordinates. Endpoint height is the maximum of
the absolute numerators and positive denominators of the two
reduced offsets. All 48 selected pairs have five shared
noncentral squares. Use every independent pair of fields and
all four sign choices on each of them.

The 1,700 interpolations give 12 straight or constant cases
and 1,688 smooth conics. No smooth conic repeats under the
dihedral key or belongs to the old conic set. In all 1,688
cases the interpolated two are the only automatic noncentral
squares, and the other three shared square fields have
independent square classes in the rational parameter field.

The class check records odd orders at each polynomial root
and at infinity. For residual common fields, their values
at the seed are squares, so any geometric relation also has
square constant class. For all eight fields, the elimination
tracks the value at the seed alongside the support vector.
A row that reduces to zero support has the constant class of
that value. Square tests on products of remaining constants
give their rank without factoring the large seed numerators.
For all eight fields, the geometric rank is 6 and the
remaining constant rank is 0 on each of the 1,688 conics.
[Census and class ranks](../evidence/witness/quadratic_interpolation.log)

## Product cover and a square-preserving chord

For each source pairing take sixteen conics, ordering by the
number of automatic squares, the number of dependencies and
the number of remaining common squares before endpoint height
and the conic key. Test every pair `f,g` of residual common
fields. All 144 selected products `G=fg` have four simple
projective branch roots, so `Y²=G(t)` has genus one.

Use a quadratic `h(t)=y₀+bt+at²` tangent at the signed point
above `t=0` and passing through either sign above `t=1`. Thus
`b=G′(0)/(2y₀)` and `a=±sqrt(G(1))−y₀−b`. The exact
factorization `G−h²=Kt²(t−1)(t−r)` gives the fourth point
at `r`. Test both orders of the endpoints and both relative
signs, one step each. The replay removes square factors and
uses conic parametrization for a two-branch product. A
constant square-class product is parametrized directly.
No degenerate product occurred in this scope.

Both individual tests are preserved by the smooth quartic
step. Indeed if `f(t)=a_f(t−α)(t−β)`, evaluate the chord
identity at `α,β` and multiply. This gives

```text
(h(α)h(β))² = K²(αβ)² f(1)f(r)/a_f².
```

The left-hand root is rational by symmetry in `α,β`, and
`f(1)` is a nonzero square. This forces `f(r)` square.
The same reasoning applies to `g`. If one factor is linear,
evaluate at its rational root instead. In that case `G` has
degree three and `K` is minus the square of the leading
coefficient of `h`, giving the same square conclusion. The
kernel checks the chord factorization, the quadratic norm
formula and the final rational square extraction.
[Lean identities](../lean/MagicSquareResearch/WitnessQuadraticInterpolation.lean)

## Outcome and exact control

The fixed range gives 576 product points. Ninety-four are
outside the positive chamber. All 482 remaining points give
positive, noncolliding grids outside the two source catalogues
and outside Bremner's orbit, with no dihedral duplicates
within the run. Both individual square tests pass at each
point. Every grid has exactly five square cells. This improves
the four forced squares of the preceding straight two-seed
experiment and leaves the full witness unresolved.

The smallest-height tied control uses seeds from different
catalogues. It interpolates `1−a−b` and `1+a−b` and uses the
product `(1−a)(1−a+b)`. Take the chord tangent at the second
seed with positive endpoint square roots. The exact parameter
is

```text
197910508183049641164366494724061233227739583056
/64543557551528392780241696170413644289486313925
```

The integer center root is `219448095675196535452821766979406390584253467345`.
The exact board is in the run log. Lean checks the two
endpoint coordinates, nonsingular interpolation, the quartic
point and both individual lifts, and the integer board with
five squares and all eight sums equal.
[Control](../lean/MagicSquareResearch/WitnessQuadraticInterpolation.lean) · [Exact run](../evidence/witness/quadratic_interpolation.log) · [Audit](../evidence/witness/quadratic_interpolation_lean.log)
