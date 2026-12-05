# Conics tangent to the magic-grid field lines

Represent a field line by `l=(1,i,j)`, with `i,j∈{-1,0,1}`,
and a dual conic by a symmetric matrix `D`. Its linear
tangency equation is `lᵀDl=0`. When `det D≠0` the primal equation
is `Pᵀ adj(D) P=0` for `P=[M:A:B]`. At a rational tangency the
contact point `Dl` is rational. Starting at any rational point `P`
on the conic, put `C=adj(D)` and use the binary quadratic map

```text
R = sU+tV,     [M:A:B]=(Rᵀ C R)P−2(Pᵀ C R)R.
```

Here `P,U,V` are independent. This map takes the second
intersection on each line through `P` and includes `P` at the
tangent parameter. A tangent field evaluates to `d L(s,t)²`
for a nonzero constant `d` and a rational linear form `L`.
Whenever all cells are positive, the ratio of two tangent
fields has class `[d₁/d₂]`. A full lift requires this ratio to be
square, independently of the projective scale. For a known
positive point the normalized square test for any field is
`F/M` square. A fixed scale matching the tangent class requires
the center to be square in that class as well.
[Arithmetic](../lean/MagicSquareResearch/WitnessTangentConic.lean)

## Five or more tangencies

Of the 126 five-sets, 98 contain a collinear triple in the dual
grid. A conic through such a triple has a line component. The
other 28 five-sets determine 18 smooth conics over ℚ in four
dihedral orbits. Two conics have six tangencies, and the other
sixteen have five. The orbit coverage follows by checking the
tangencies of the candidate matrices on the nine dual points.
Five points in general position uniquely determine the conic,
since a second conic would have five intersections with a
smooth irreducible conic. The six entries below are ordered as
`D₀₀,D₀₁,D₀₂,D₁₁,D₁₂,D₂₂`.

| Representative | Tangencies | Tangent square-class multiplicities |
| --- | ---: | --- |
| `(0,1,-2,-2,-2,4)` | 5 | `6:2`, `−2:1`, `1:1`, `−3:1` |
| `(2,0,0,-2,-1,-2)` | 6 | `3:3`, `1:3` |
| `(4,-1,0,-2,0,-4)` | 5 | `1:2`, `2:2`, `3:1` |
| `(6,-1,-1,-4,-1,-4)` | 5 | `3:3`, `2:2` |

Each row has a pair with a nonsquare ratio of constants, so
every smooth conic with at least five field tangencies is
excluded from full lifts. In the first row a pair also has
opposite signs at nonzero evaluations. Lean checks the finite
coverage, nonsingularity of the four representatives, the
additional sixth tangencies and the conflicting factor pairs.
[Classification log](../evidence/witness/tangent_conic_classify.log) · [Lean audit](../evidence/witness/tangent_conic_lean.log)

## Four tangencies through Bremner

Use `P₀=[180625:-41496:138600]`. A four-set without a collinear
triple has a pencil of dual conics. Choose coordinates on the
dual plane making the first three points coordinate points
and the fourth their sum by rescaling the three basis points.
The dual matrix has zero diagonal with off-diagonal entries
`α,β,γ` satisfying `γ=−α−β`. If the coordinates of the primal
seed in this basis are `p,q,r`, its fourth evaluation is
`p+q+r`. The equation `P₀ᵀ adj(D) P₀=0` in the pencil is

```text
−(p+r)² α² + 2(qr−p(p+q+r)) αβ − (p+q)² β² = 0.
```

Its discriminant is `−16pqr(p+q+r)`. The three singular
directions have `αβγ=0` and are excluded by the nonzero pair
sums `p+q,p+r,q+r`. Of 78 four-sets in general position,
14 have square discriminant. The four evaluations at the
seed are squares in each accepted set, so the four tangent
classes coincide relative to the center. All 28 solutions
are distinct smooth conics with exactly four tangencies.
The discriminant identity and the finite count have Lean
certificates. [Seed board](WitnessBremnerPencil.md) · [Arithmetic](../lean/MagicSquareResearch/WitnessTangentConic.lean)

On these 28 conics, retaining all seven seed squares gives
genus 5 in every case. The three residual quadratic fields
have six distinct simple geometric zeros. Forcing two residual
squares gives a genus-one cover. We took every such pair
that includes `M` if the center is absent from the tangencies,
giving 72 covers in total.

## One exact lift per ordering

Move the seed to parameter `(s,t)=(1,0)` and divide the binary
forms by the common square scale at that point. The first
residual field has coefficients `(r²,b,a)`. The line
`U=r+λt` at `s=1` gives the conic substitution

```text
[s:t]=[λ²−a : b−2rλ],   λ=b/(2r)+τ.
```

The second residual field becomes a quartic `G(τ)` with a
nonzero square at `τ=0`. Match its square root to order two
there by a quadratic `v+wτ+uτ²`. The residual equation is
`G(τ)−(v+wτ+uτ²)²=τ³(c+dτ)`. Take the other root `τ=−c/d`
once for each ordering of the chosen pair. The conic
parameter and the quartic equation force both residual
squares, so every retained positive point has at least six.

All 144 steps were defined. Forty fell outside the positive
chamber. The 104 remaining points give 52 positive,
noncolliding grids after taking dihedral orbits and excluding
Bremner's seed. Each has exactly six square entries and retains
neither of the two extra missing square tests at the original
seed. In particular these grids lack a complete pair on the
`A` corner axis before dihedral normalization, so the earlier
catalogue requiring both square corner pairs does not cover
them. None lies on the four special directions of the previous
Bremner pencil, even allowing a dihedral transform. Two have
integer center root at most `10¹⁵` in the displayed scaling.
The finite scope is a single quartic step on each ordered pair
with no center-height cutoff.
[Replay](../evidence/witness/tangent_conic.py) · [Exact run](../evidence/witness/tangent_conic_run.log)

## Control grid

The six-square control of smallest normalized coordinate
height in the run uses tangencies at `(-1,-1),(0,-1),(1,0),(1,1)`
and forces `M` and `M+A-B` on the residual cover. The osculation
parameter is `−7926284/49268333785275`. The normalized coordinate
height is `189820773815870987701500625`, while the center root
of its exact integer grid is `13777546001225`.

```text
149051400618920108599538329   86581215259331096104624321  333829705569361758400339225
374599078766312637502301521  189820773815870987701500625    5042468865429337900699729
 45811842062380217002662025  293060332372410879298376929  230590147012821866803462921
```

All eight lines sum to `569462321447612963104501875`. The
kernel checks the nonzero determinant, the four tangent
lines, incidence of both points, recovery from the conic
parameter, the normalized offsets and the exact six-square
grid. Its root is below the previously reported center bound
for seven-square searches. [Control proof](../lean/MagicSquareResearch/WitnessTangentConic.lean)

