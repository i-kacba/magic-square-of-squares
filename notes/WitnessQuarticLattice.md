# Two independent directions on the quartic fibers

The ratios `12/35` and `20/21` are leg slopes of the primitive
triangles `(12,35,37)` and `(20,21,29)`. Their numerators times
denominators both equal 420, so they occur in squareclass 105
of the paired catalogue. The two fixed-slope quartics therefore
share the integral elliptic curve and the independent points

```text
E: Y²=X³+420²X
P=(1225,45325)      Q=(441,12789).
```

Here `P` is the `x=1` seed for `12/35` and `Q` is the `x=1` seed
for `20/21`. On either fiber, `X=B²x²` and `Y=B³xW`. Both points
have square abscissa, so the first 2-descent character shows that
every nonzero mixed combination has square abscissa. The other
leg slope on either fiber is `x²/z=X/420`. [Orbit formulas](../lean/MagicSquareResearch/WitnessQuarticOrbit.lean)

## Independence and torsion

The normalized 2-isogeny onto `F: v²=u³−210²u` has affine formula

```text
u=(X+420²/X)/4,      v=Y(1−420²/X²)/8.
```

For `R=(-90,1800)` and `S=(240,1800)` on `F`, the images of
`P,Q` are `2(R+S)` and `−2R`, respectively. The established
split Kummer certificate shows that `R,S` are independent modulo
torsion. Indeed, a dependence would give a torsion combination
with an odd coefficient after dividing out common factors of 2.
Its Kummer triple would then be a torsion triple, which the
certificate excludes. Applying the isogeny to a dependence of
`P,Q` would give a dependence of `R,S`. Thus `E` has rank at
least two and no nonzero mixed combination belongs to a seed's
cyclic subgroup modulo torsion. [Arithmetic](../lean/MagicSquareResearch/WitnessQuarticLattice.lean) · [Kummer certificate](../lean/MagicSquareResearch/WitnessEllipticLift.lean)

Good reduction at 11 and 19 gives 12 and 20 points, so the
rational torsion order divides four. The only rational point of
order two is `T=(0,0)`. An order-four point would double to `T`,
forcing `X²=420²` by the duplication formula. The curve forces
`X>0` and at `X=420` it would require 840 to be square. Thus the
torsion is exactly `{O,T}`. Translation by `T` sends `x` to `z/x`
and preserves all square tests, multiplying their inputs by
`(z/x²)²`. Negation preserves `x`. The residue counts and the
nonsquare 840 are checked in Lean. The arguments use the
classical elliptic group law and reduction and Kummer maps.
[Kernel arithmetic](../lean/MagicSquareResearch/WitnessQuarticLattice.lean) · [Elliptic curve arithmetic](https://doi.org/10.1007/978-0-387-09494-6)

## Local criterion for the mixed coefficients

The abscissae of `2P`, `2Q`, and `P+Q` all have 2-adic valuation
−2, so the three points lie in the formal group over `ℚ₂`. If
`m+n` is even then `mP+nQ=((m−n)/2)(2P)+n(P+Q)` also lies there.
For nonzero such points, the rational `x` has odd numerator and
even denominator. The primitive homogeneous center numerator
is then 2 modulo 4, and the same residue holds for the two
other tests. This excludes every lattice point with even
coefficient sum, with or without the torsion shift. Lean checks
the abstract subgroup implication and the valuation inputs.
[Uniform section of the certificate](../lean/MagicSquareResearch/WitnessQuarticLattice.lean) · [Center residue](../lean/MagicSquareResearch/WitnessQuarticOrbit.lean)

For these particular seeds the sharper condition is exact over `ℚ₂`.
All three values `C,C+D,C-D` are squares if and only if `m+n` is
`1` or `7` modulo 8, for every nonzero mixed point and its torsion
translate. Indeed `X(8P)` and `X(P-Q)` both have valuation −6.
Thus `8P` and `P-Q` belong to the formal subgroup whose parameter
has valuation at least three. In that quotient `mP+nQ` is
congruent to `(m+n)P` and indices for `P` can be reduced modulo 8.
For odd sums take representatives `±P` and `±3P`. Their abscissae
are 9 and 1 modulo 16, respectively. Lean checks these inputs
from the exact elliptic formulas.

To see that this subgroup preserves the integral abscissa modulo
16, let `(a,b)` be the integral point being translated. For a
nonidentity formal point use `t=-X/Y` and `u=1/X`. Then
`u=t²(1+420²u²)`, with `8 | t` and `64 | u` in `ℤ₂`. The secant
slope is `−(1+btu)/(t(1-au))`. Writing `k=420²`, the change in
abscissa is exactly

```text
(1+ku²)(2a+2bt+(b²t²−a²)u)/(1−au)² − 2a + ku.
```

The denominator is a unit, and every term except the two `2a`
terms vanishes modulo 16. The identity point preserves the
abscissa directly. Thus for an odd coefficient sum, `x²=X/B²`
is 1 modulo 16 for sums `±1` and 9 modulo 16 for sums `±3`, since
both values of `B²` are 9 modulo 16. Now `C/4` is a unit with
residue `(1+x²)/2` modulo 8. Also `D/4` is divisible by 8. The
2-adic square criterion for units gives the claimed equivalence.
The replay checks this rule at each point of the finite range.
[Congruence inputs](../lean/MagicSquareResearch/WitnessQuarticLattice.lean) · [Replay](../evidence/witness/quartic_lattice.py)

## Local viability

At either seed the four tested expressions `W²,C,C+D,C-D` are
nonzero squares, so they remain squares in a neighborhood over
each `ℚ_p`. For any finite list of primes, multiples of the other
independent point can be chosen arbitrarily close to the
identity at those primes. This follows by reduction into a finite
quotient modulo a sufficiently small open subgroup in the
product of the local elliptic groups. Adding these multiples to
the seed gives genuine mixed points meeting all specified local
tests, with unbounded rational slope height. Reduction to the
seed's axis at some primes is compatible with global
nondegeneracy.

## Exact mixed range

The replay uses `1≤m≤8` and `1≤|n|≤8` on both fibers, taking
`m>0` under simultaneous sign reversal. It checks all three
values `C,C+D,C-D` for positive, noncolliding grids outside the
catalogue. It excludes the reserved primitive triangle
`(161,240,289)` in either parameter.
Four of the 128 representatives per fiber are inside the old
catalogue. All 124 remaining representatives per fiber are
positive, noncolliding and outside the catalogue. Every one
fails each of the three exact global square tests. In each
fiber 62 points have the even-sum obstruction and 32 pass all
three local square tests in `ℚ₂`.

The largest result is two of the five global square tests,
giving six square cells through the automatic corner pair and
four edges. A control on `20/21` is `2P+5Q`, with

```text
x = 3612204939733321 / 25583021153385809
h(x²/z) = 13092687015648118531621559939606189.
```

Here all three input values are squares over each `ℚ_p` for
primes up to 23, and the global tests fail. The replay strips the
valuation and checks the square unit for each prime. Lean checks
the mixed point arithmetic, the hypotenuse and catalogue cutoff,
noncollision and all five square outcomes for the control. The
upper bound in the finite range comes from the exact integer
square-root replay. Run `python3 -B witness/quartic_lattice.py`.
[Replay](../evidence/witness/quartic_lattice.py) · [Exact counts](../evidence/witness/quartic_lattice.log) · [Lean audit](../evidence/witness/quartic_lattice_lean.log)
