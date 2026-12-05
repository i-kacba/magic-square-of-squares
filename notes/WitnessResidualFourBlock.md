
# Two-block recovery in the squarefree 1:1:2:2 signature

Use the sorted columns of `SquarefreeDoublePair.pattern`.
Denote the two blocks with a balanced position by `A,B`, and the
two fully extreme blocks by `C,D`. Row types are numbered
0, 1, 2 and 3 in that order. Row complementations are absorbed
by conjugating the corresponding factors before aggregation.
Column complementations conjugate the whole column and preserve
the absolute offset. All later physical column assignments and
signs remain free. The argument concerns this rank-three
signature. [Row theorem](../lean/MagicSquareResearch/SquarefreeDoublePairRows.lean) · [Projection conditions](../lean/MagicSquareResearch/SquarefreeDoublePairGeometry.lean)

Set `P=A⁴`, `Q=B⁴`, `Z=C⁴`, `W=D⁴`.
Conjugate the whole columns numbered 1 and 2, which have
the conjugated fourth-row sign. The result is four words of
the form `W Uⱼ`, with

```text
U₀ = PQ Z
U₁ = conjugate(PQ) Z
U₂ = P N(B)² conjugate(Z)
U₃ = N(A)² conjugate(Q) conjugate(Z).
```

Here `N` is the Gaussian norm. The two real factors
`N(A)²,N(B)²` record the balanced positions. Lean checks
this table against the four digits of `pattern` and verifies
preservation of offset magnitudes. [Pattern bridge](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean)

## Eliminate both full blocks

After a physical permutation and independent signs, denote the
four stripped words in corner, corner, sum, difference order
by `V₀,V₁,V₂,V₃`. Put `F=V₂−V₀−V₁` and
`H=V₃−V₀+V₁`. The two edge equations are
`Im(FW)=Im(HW)=0`. These are homogeneous linear equations
in the real and imaginary parts of `W`.

Their determinant vanishes precisely when
`area(F,H)=Re(F)Im(H)−Im(F)Re(H)=0`. If it is nonzero
the only solution is zero. When it vanishes, both errors
still have odd real part. Indeed an odd-norm Gaussian fourth
power has odd real part and even imaginary part. Balanced
factors are odd real integers, and each error sums three
signed terms. The kernel is therefore a single rational line
with direction `conjugate(F)`.

With `A,B` fixed, the errors are each linear in
`x=Re Z,y=Im Z`. The determinant becomes the homogeneous
quadratic `a x²+bxy+c y²`. For `a≠0`, a rational direction
has `y≠0` and is one of
`(-b±√(b²−4ac):2a)`. For `a=0` use the factorization
`y(bx+cy)`, including `(1:0)`. The replay records
identically zero forms as unresolved. None occurs in the
specified ranges.

Each recovered direction is reduced to coprime integers.
A primitive Gaussian integer of odd norm has primitive
fourth power, so a valid direction must have norm `n⁴`.
When this integer test passes, exact Gaussian square roots
of each sign recover every possible fourth power. For a
square root with prescribed norm `L` and squared value
`r+is`, its coordinate squares are `(L+r)/2,(L−r)/2`.
The mixed term checks the relative coordinate signs.
This applies first to `Z`, then to the unique direction
for `W`. The replay checks coprimality, squarefree norms,
and all nine fields if both recoveries succeed.
[Replay](../evidence/WitnessResidualFourBlock.py) · [Primitive norm reduction](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean)

The previous extreme-prime scan searches signed triples of
complementary words with a missing prime. The fixed all-unit
argument also uses two edges, with all four columns extreme.
Here the two balanced factors remain in the explicit table,
the missing block may be composite, and varying the third block
is reduced to a projective quadratic. [Extreme prime](WitnessExtremePrime.md) · [All-unit fixed triple](../lean/MagicSquareResearch/FourPrimeAllUnitFixed.lean)

## Exact range

Choose Gaussian representatives `x+iy` with
`0<y<x`, opposite coordinate parity, coprime coordinates,
and squarefree norm. Use both conjugations independently.
The norm of the first starred block is composite and has
a prime outside `{5,13,17,29,1000033,1000037}`, the prior
four-prime complement set. The two starred norms are
coprime. For this range their roles are ordered and the two
fully extreme roles are unrestricted in height. Every pair
is tested with 24 physical permutations and eight sign
vectors. A simultaneous sign reversal preserves the two
edge equations.

| Real coordinate of A | Maximum real coordinate of B | Coprime pairs before conjugation | Quadratic forms | Forms with rational directions | Unique direction tests per oriented pair |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2–16 | 16 | 310 | 238080 | 119040 | 34720 |
| 17–22 | 20 | 869 | 667392 | 333696 | 97328 |
| 23–28 | 20 | 1693 | 1300224 | 650112 | 189616 |
| Total | | 2872 | 2205696 | 1102848 | 321664 |

The last column counts tests after deduplicating directions
within each oriented pair, then summing over the pairs.
Each of the 1,102,848 forms with rational directions has
two distinct such directions. Every recovered primitive
direction has norm different from an integer fourth power.
This excludes every third and fourth block in the indicated
ranges, with no bound on either full block.
[First range](../evidence/WitnessResidualFourBlockBox0.log) · [Second range](../evidence/WitnessResidualFourBlockBox1.log) · [Third range](../evidence/WitnessResidualFourBlockBox2.log)

## Modular certificate and recovery controls

Modulo 241, use the three coordinate classes represented by
`13±4i`, `7±2i`, `8±3i` in row order. Their exact
representative norms are 185, 53 and 73. The determinant
is nonzero for every combination of conjugates, physical
permutation, and sign vector. Lean verifies the residue
table and lifts it to arbitrary blocks in the same classes.
It excludes every nonzero fourth block in this modular
range. [Residue theorem](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean) · [Replay](../evidence/WitnessResidualFourBlockFixed.log)

For the eligible starred pair `(11+8i,3+2i)`, physical
columns `(0,2,1,3)` with signs `(+,+,−,+)` give a
singular rational third direction `176−57i`. The two
errors are parallel and the fourth direction is `176+57i`.
The third norm is `34225=185²`, strictly between
`13⁴` and `14⁴`. The other rational direction and its
fourth direction are in the same log. A separate linear
control recovers the admissible fourth power
`(5+2i)⁴=41+840i` from its two edge errors.
[Singular directions](../evidence/WitnessResidualFourBlockFixed.log) · [Fourth recovery](../evidence/WitnessResidualFourBlockControl.log)

There is also a complete rank-one control in the actual digit
pattern. Take `z=5+2i` and blocks
`(z²,conjugate(z²),z,conjugate(z))`. The two projective
third directions are `41+840i` and `840−41i`.
The first recovers `Z=z⁴` and then `W=conjugate(z)⁴=41−840i`.
Both nonzero errors give the recovered line, and all four
offsets are zero. The Gaussian norms are `841,841,29,29`,
so the control deliberately has overlapping supports and
repeated fields. It exercises both fourth-root steps in the
same arithmetic used by the search. [Pattern control](../evidence/WitnessResidualFourBlockPatternControl.log)

The bounded computation concerns the stated starred blocks.
Lean independently checks the projection identities, the
quadratic determinant and discriminant identities, the norm
recovery lemma, the infinite modular class and the controls.
[Source](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean) · [Axiom audit](../evidence/WitnessResidualFourBlockLean.log)
