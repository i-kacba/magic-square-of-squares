# Lines through Bremner's seven-square grid

Bremner prints his example in the following orientation. Plain integer
entries in the display are the two nonsquares.

```text
373²      289²      565²
360721    425²       23²
205²      527²      222121
```

All eight sums are 541875. In the integer centered grid the center
is `M=180625`, `A₀=-41496`, and `B₀=138600`. Thus the normalized
point is `(−41496/180625,5544/7225)`. Write `S=A+B`, `T=A−B`.
The six square noncentral forms at the seed are `M+A`, `M±B`,
`M±S`, and `M+T`. The missing cells are `M−A` and `M−T`, in
positions `(2,2)` and `(1,0)` with zero-based indices.
[Bremner, p. 290](https://www.impan.pl/shop/publication/transaction/download/product/110732?download.pdf#page=2) · [Kernel normalization](../lean/MagicSquareResearch/WitnessBremnerPencil.lean)

## Branch-point count

For direction `(d,e)≠(0,0)` use the line parameter `t` with
`A=A₀+dt`, `B=B₀+et`. Each of the six imposed forms is
`F_i(t)=F_i(0)(1+c_i t)`, with `F_i(0)` a nonzero square.
A constant form contributes no condition. Two nonconstant forms
with the same zero have equal `c_i` and impose one condition.
For `r` distinct nonzero coefficients the square-root function
field has degree `2ʳ`. The finite zeros and infinity are its
`r+1` branch values, each with inertia two. Riemann–Hurwitz gives
genus `1+2^(r−2)(r−3)`.

The only exceptional directions are zeros and pairwise mergers
of the six normalized linear coefficients. There are 13 such
projective directions. Four have `r=4` and nine have `r=5`.
All other directions have `r=6`. The slopes `e/d` with `r=4`
are exactly `0`, `−1`, `42025/41496`, and `138600/139129`.
The two positive fractional slopes pass through the triple
intersections `(A,B)=(0,M)` and `(-M,0)` respectively. Lean
checks the finite arithmetic for all zeros and mergers, including
the vertical direction.

Thus retaining all seven original squares has genus at least
five on every line in this pencil. The sharp maxima on this
pencil are six specified seed squares in genus one and five in
genus zero. At either triple intersection keep the three forms
sharing one zero and any two of the other three forms to obtain
six squares with three branch factors. Keeping just one of the
other forms gives five squares and two factors.
[Branch check](../lean/MagicSquareResearch/WitnessBremnerPencil.lean) · [Enumerated directions](../evidence/witness/bremner_pencil.log)

## Group arithmetic

A six-square recipe keeps five of the six original noncentral
forms. After removing constants and merging equivalent factors
there are three representatives `c_i+k_i t`, each `c_i` a
square and each `k_i` nonzero. Put `K=k₁k₂k₃`. The monic cubic
and reversible square tests on the chosen Kummer coset are

```text
X=Kt,   Y=K sqrt(c₁+k₁t) sqrt(c₂+k₂t) sqrt(c₃+k₃t)
Y²=(X+k₂k₃c₁)(X+k₁k₃c₂)(X+k₁k₂c₃).
```

The seed lies at `X=0`. Odd multiples have the same Kummer
triple as the seed, which recovers three individual squares
because `X+Kc_i/k_i=(K/k_i)(c_i+k_i t)`. Constants and merged
forms then recover the six square cells, including the center.
Lutz–Nagell or the full-2-torsion bound in Mazur's theorem
certifies infinite order for the ten seeds tested.
[Cubic identity](../lean/MagicSquareResearch/WitnessBremnerPencil.lean) · [Elliptic descent](https://doi.org/10.1007/978-0-387-09494-6)

## Exact range and new grid

There are 14 six-square genus-one recipes from the full pencil.
Four hold `B/M=5544/7225` fixed and belong to the already excluded
fixed-corner problem. The other ten recipes were tested at
`3P,5P,7P,9P,11P`, modulo simultaneous sign of the elliptic point.
Four of the 50 representatives are outside the positive chamber.
The other 46 are positive, have pairwise distinct cells, and lie
outside the dihedral orbit of the original normalized grid. All
three additional rational square tests fail individually at
each of these 46 points.
[Fixed-corner proof](Corner5544.md) · [Exact run](../evidence/witness/bremner_pencil.log)

The smallest line-parameter height among the tied new six-square
grids occurs at `3P` in direction `(139129,138600)`. It omits `M+B`
from the forced pair list and uses `M−B`, `M−S`, `M+T` as the
three branch representatives. Its line parameter is

```text
t = 212154902610708329340432 / 706658269039940155277089.
```

The absolute line-parameter height is the denominator above.
Clearing the root denominators gives the separate integer center
root `e=357267616564025` and the following board.

```text
127833557758583073016351079209     99236341315428109508911441  254987655436119070514912611225
254794247522875188045485732641  127640149845339190546924200625     486052167803193048362668609
   292644254559310578935790025  255181063349362952984339489809  127446741932095308077497322041
```

All eight lines sum to `382920449536017571640772601875`. Lean
checks the third multiple, both normalized offsets, the exact
grid with six square cells, and all eight sums. The finite
upper bound within the experimental range comes from the exact
integer square tests in the replay.
[Replay](../evidence/witness/bremner_pencil.py) · [Kernel audit](../evidence/witness/bremner_pencil_lean.log)
