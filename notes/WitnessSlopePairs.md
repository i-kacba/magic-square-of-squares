# Pairing rational Pythagorean leg ratios

Take positive rational slopes `p>q` with `1+p²` and `1+q²`
rational squares and with `p=d a²`, `q=d b²` in one squareclass.
Choose `a>b>0` and put `x=dab`, `y=(a+b)/(a-b)`. In the two-parameter
criterion, the two squares on the first corner axis follow from

```text
M+A = (2b/(a-b))² (1+p²)
M-A = (2a/(a-b))² (1+q²).
```

The remaining tests are `M`, `M+B`, and `M-B`. Conversely, when
`x,y>1` and the first corner pair is square, set `a=(y+1)/(y-1)`,
`b=1`, and `d=x/a`. These formulas recover `p=x(y+1)/(y-1)` and
`q=x(y-1)/(y+1)` and yield the required slope square tests.
[Criterion](../lean/MagicSquareResearch/RationalCornerTests.lean) · [Parametrization](../lean/MagicSquareResearch/WitnessSlopePairs.lean)

## Catalogue and symmetries

Replacing `x` or `y` by its negative only flips a corner offset.
Replacing either by its inverse multiplies the entries by a rational
square and reverses the sign of one offset. With `AB≠0` the positive
domain `x>1, y>1` therefore suffices. Exchanging `p,q` changes the
sign of `y`. Inverting both slopes and exchanging them sends `x` to
`1/x` with the same `y`. Thus `p>q` and `pq>1` choose the canonical
orientation outside `pq=1`. The case `pq=1` gives `A=0`.

A reduced slope `u/v` is eligible exactly when `(u,v,h)` is a
primitive right triangle. Its class is the squarefree part of `uv`.
For Euclidean parameters `r>s>0` of opposite parity with `gcd(r,s)=1`,
factor `uv` as `2rs(r+s)(r-s)`. The odd parameter, the doubled
even parameter, `r+s`, and `r-s` are pairwise coprime. Multiplying
their squarefree parts gives the class of either orientation.

Within each class, every primitive triangle contributes two reciprocal
slopes. For two distinct triangles, let `p>q₀>1` be their ratios of
larger to smaller leg. The canonical orientation pairs are `(p,q₀)`
and `(p,1/q₀)`. A pair from the same triangle consists of reciprocal
slopes and is degenerate. The search omits the reserved primitive
triangle `(161,240,289)` either as the `x` or the `y` circle. In the
positive domain the corresponding Euclidean parameters are `15/8`
and `23/7`. It tests positivity and distinctness before ranking the
candidates. [Replay](../evidence/witness/slope_pairs.py)

## Bounded result

The pilot at primitive hypotenuse `h≤131072` found 1638 canonical
pairs across classes of at most seven triangles. The full run used
`h≤1048576` for each slope and found 166870 primitive triangles
and 333740 oriented slopes. The largest class contained eleven
triangles. There were 5608 canonical pairs from distinct triangles.
The reserved fiber accounted for ten. All 5598 remaining pairs gave
positive, distinct grids and passed exactly two of the five square
tests, corresponding to six square cells. Zero passed `M`, and zero
passed either of the two individual `M±B` tests. The counts come
from the integer square-root checks. Lean verifies the parametrization
and the attained maximum's example. [Pilot](../evidence/witness/slope_pairs_profile.log) · [Full run](../evidence/witness/slope_pairs.log) · [Kernel audit](../evidence/witness/slope_pairs_lean.log)

## Dyadic obstruction

For different `|v₂(p)|` and `|v₂(q)|`, both `v₂(x)` and
`v₂(a/b)` are nonzero. The primitive numerator and denominator of
`x` then have opposite parity. Those of `y=(a/b+1)/(a/b-1)` are both
odd, since the numerator and denominator of `a/b` have opposite
parity. On the common integer scale, `M≡2 (mod 4)` and `B≡0 (mod 4)`.
All three remaining tests fail. This accounts for 3290 pairs. The
2308 pairs with equal absolute valuations also failed all three tests
under exact integer square roots. [Exact run](../evidence/witness/slope_pairs.log)

## Control point

The class `d=3` contains `p=1200/49` and `q=4/3`, from primitive
hypotenuses `1201` and `5`. They give `x=40/7`, `y=37/23`, and the
integer-scaled values `M=3129802`, `A=2639802`, `B=470400`.
The two automatic corner roots are `2402` and `700`. The four
edge roots are `140`, `2498`, `2302`, and `980`. All nine cells
are positive and distinct. Here `M`, `M+B`, and `M-B` each have
residue 2 modulo 4. [Kernel certificate](../lean/MagicSquareResearch/WitnessSlopePairs.lean)
