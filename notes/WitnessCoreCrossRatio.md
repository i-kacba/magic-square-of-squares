# A fixed residual-core cross ratio

This witness search fixes one labeled value
$q=h_{00}h_{11}/(h_{01}h_{10})=10295/8119$ in the arithmetic rearrangement
`CubeCore.position`. Here $h_{ij}$ denotes a positive square root.
On a primitive board $h_{ij}=d_i e_j c_{ij}$, and the row and column
contents cancel in $q$, giving $c_{00}c_{11}/(c_{01}c_{10})$.
The input to the search is this reduced ratio.

## A positive control and the symmetry scope

Use the positive six-square grid from
`WitnessCoreTwoRows` after reversing the columns of the arithmetic
rearrangement. Its first two arithmetic root rows are $(497,353,47)$
and $(805,725,635)$, and its three offsets are
$(m,a,b)=(525625,401016,-122400)$. The grid has nine distinct positive
entries and line sum $1576875$. Its three remaining arithmetic entries
are nonsquares. The displayed northwest ratio is
$497\cdot725/(353\cdot805)=10295/8119$. This supplies an actual point in
the positive real chamber $|a/m|+|b/m|<1$.
[Source control](WitnessCoreTwoRows.md) · [Lean control](../lean/MagicSquareResearch/WitnessCoreCrossRatio.lean)

Put $x=a/m,y=b/m$. The board symmetries act by signed permutations of
$(x,y)$. Interchange of $x,y$ fixes the labeled ratio. The possible
squared ratios under all board symmetries are

$$
R_{\epsilon,\delta}
=\frac{1+\epsilon x+\delta y}{(1+\epsilon x)(1+\delta y)}
\qquad(\epsilon,\delta\in\{-1,1\}).
$$

The tested marker is $R_{-,-}=q^2$. Sign changes can change the marker
to another value. The exclusion applies to a board whenever an
orientation gives this exact reduced ratio.

## Rational section

For $R=q^2$ the northwest equation and the resulting section are

$$
R(1-x)(1-y)=1-x-y,\qquad
y=\frac{(R-1)(1-x)}{R(1-x)-1}.
$$

In the positive chamber both factors $1-x,1-y$ are nonzero.
A zero denominator in the section is inconsistent with the northwest
equation because $R\ne1$. Also
$R-1=-xy/((1-x)(1-y))$, so a board with distinct entries has $R\ne1$.

The two squares $1\pm x$ put their roots on $r_+^2+r_-^2=2$.
Rotate $(1,1)$ by the rational unit-circle parametrization to get
$x=4t(1-t^2)/(1+t^2)^2$. This covers the rational circle, including the
point at infinity where $x=0$ and the chamber is empty. The solver
computes $y$ and checks all nine rational values, positivity,
distinctness and the eight sums. A full lift can be made integral
by clearing square-root denominators and then made primitive by
dividing the roots by their common gcd. This preserves $q$.

The finite replay uses $\max(|\operatorname{num}t|,\operatorname{den}t)\le512$,
including all signs and with positive denominator. Of 319,407 reduced
parameters, 96,240 gave positive distinct grids. There were 96,236
three-square parameters and four six-square parameters
$t=17,9/8,-8/9,-1/17$. The four parameters give the same oriented point,
which is the six-square control with interchanged axes. The concrete
$t=1/4$ check also gives a positive distinct point on the section.
[Exact replay](../evidence/WitnessCoreCrossRatio.Search.log)

## All-height exclusion and uniform divisors

Write $q=u/v$ with positive coprime integers. The arithmetic grid has
$H_{ij}=m+(i-1)a+(j-1)b$ and $m=e^2$. The ratio of the two outer
entries to their adjacent middle entries gives

$$
\frac{H_{20}}{H_{10}}=2-R(1-x),
\qquad
\frac{H_{02}}{H_{01}}=2-R(1-y).
$$

On a full integer square board the numbers
$2(ve)^2-(u h_{01})^2$ and $2(ve)^2-(u h_{10})^2$ are integer squares.
Each is a rational square by multiplying the respective identity by
$(ve)^2$. An integer that is a rational square has an integer square
root.

Suppose a prime $p\equiv3\bmod4$ divides $v$. Then $u$ is a unit modulo
$p$, and neither of those two integer squares can be the negative of a
nonzero square. Thus $h_{01}\equiv h_{10}\equiv0\bmod p$. The affine
relation $h_{00}^2+e^2=h_{01}^2+h_{10}^2$ then forces $p\mid e$.
Primitiveness rules this out by the existing centre-prime theorem.
Consequently all prime factors of $v$ are $1\bmod4$, since primitive
roots are also odd. For the control, $8119=23\cdot353$, and
$23\equiv3\bmod4$. Lean proves the uniform denominator restriction and
uses it to exclude the whole control fibre.

If $p\equiv3\bmod8$ divides $u$, then $p$ divides neither $v$ nor $e$.
The cross equation implies $h_{00}\equiv0\bmod p$. At the opposite cell
this forces $h_{22}^2\equiv2e^2\bmod p$. Two is a nonsquare in this
prime class, so $p$ cannot divide $u$. Lean also checks this restriction.

The reduced ratio gives $u\mid h_{00}e$ and $v\mid h_{01}h_{10}$.
Expanding the cross equation gives the further divisibility
$u^2-v^2\mid ab$ by coprimality with $v^2$. The square-minor
congruence of the primitive core gives $576\mid u^2-v^2$.
The square gap for the control is $40068864=2^8 3^3 11\cdot17\cdot31$.
[Centre primes](../lean/MagicSquareResearch/ResidueBranches.lean) · [Minor congruence](../lean/MagicSquareResearch/CubeCoreCongruence.lean) · [Kernel results](../lean/MagicSquareResearch/WitnessCoreCrossRatio.lean)

There is an independent obstruction at seven. In a primitive board
$e$ is a unit at seven, so the normalized affine grid can be reduced
modulo seven. The finite residue test allowing all nine squares
leaves $(x,y)$ equal to $(0,0),(0,1),(0,-1),(1,0),(-1,0)$.
The control has $R=4\bmod7$. If $x=0$ then the first ratio above has
residue $2-4=5$, a nonsquare. If $y=0$ the second ratio gives the
same obstruction. These ratios are rational squares and are integral
at seven, so their residues would be squares. The finite residue check
also appears in the program control.

## Reproduction

From the experiment directory
with the existing shared control and compute slot active, run each slice
separately.

```sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreCrossRatio.py control
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessCoreCrossRatio.py scan 512
lake build +MagicSquareResearch.WitnessCoreCrossRatio
```
