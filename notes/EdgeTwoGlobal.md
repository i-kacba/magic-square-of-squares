# One remaining cover for the edge 24/25

The two surviving factor tuples in [EdgeFourGlobal.md](EdgeFourGlobal.md)
each force the split cubic Kummer profile of their repeated-cell point.
An involution preserves the value of $v$ and lets us use only the cover
through $t=1309$.

## Fixed profiles

Let $t=m/n$ with $m,n>0$ coprime. The equation for the integral
ordinate $Y$ is $Y^2=nm(m+51n)(m+4851n)$. Coprimality makes $n$ a
square. Extract the positive squarefree parts $d_0,d_1,d_2$ of the
other three factors. A prime of odd valuation in any one factor must
divide a second factor, hence divides a difference of their roots.
This yields
$$
d_0\mid3927,\qquad d_1\mid510,\qquad d_2\mid2310,\qquad
d_0d_1d_2\text{ is a square}.
$$
The integer proof uses squarefree divisibility and also shows that
the three factors are exactly $d_i$ times integer squares.

For both covers, reducing the factor equations modulo 2 or 3
shows that $n=0$ implies $m=0$ in the residue field. Thus the
primitive denominator is a unit at both primes. Because $n=s^2$,
we can scale to $n=1$ modulo 81 and 64 without changing any of the
required square classes. The four factor equations, the cubic and
the three individual residual tests give these necessary rows.

| Factor tuple | $t\bmod81$ | $t\bmod64$ | Forced profile |
| --- | --- | --- | --- |
| $(15,42,2,35)$ | $27,54$ | $29,61$ | $(21,15,35)$ |
| $(935,238,22,35)$ | $13,40,49,67$ | $29,61$ | $(1309,85,385)$ |

Of the 128 divisor triples with square product, the rows modulo 81
leave eight per cover. The rows modulo 64 leave the displayed profile.
The eligible rows and the implication for every divisor triple are
checked by kernel computation. See [EdgeTwoGlobalKummer.lean](../lean/MagicSquareResearch/EdgeTwoGlobalKummer.lean)
and [EdgeTwoGlobal.lean](../lean/MagicSquareResearch/EdgeTwoGlobal.lean).

## Exact formulation on one cover

With $B=247401$, the involution
$$
(t,y,v)\longmapsto(B/t,By/t^2,v)
$$
preserves the open interval, the cubic, and
$\operatorname{quartic}(t)=(2yv)^2$.
The four factors are reversed and rescaled by
$5049/t,2499/t,99/t,49/t$. The three cubic factors become
$B/t,\ 51(t+4851)/t,\ 4851(t+51)/t$.
Substituting the forced profile of the first cover gives exactly the
factor tuple and cubic profile of the second. In particular, the
known point at $t=189$ maps to $t=1309$.

For $-25<v<25$, `six_iff_single_cover` retains all three residual
square tests at the roots reconstructed on this one cover. The
condition $v^2=576$ on the cover is equivalent to $t=1309$. The
factorization for the forward implication is
$$
(t^2-B)^2-196t(t+51)(t+4851)
=(t-189)(t-1309)(t+231)(t+1071).
$$
The interval discards the negative roots and the cubic class
$t=1309r_0^2$ rules out 189. Thus the remaining question is whether
the single exact cover with all three tests has any point with
$t\ne 1309$. See [EdgeTwoGlobalLift.lean](../lean/MagicSquareResearch/EdgeTwoGlobalLift.lean).

The collision point was also projected to each of the 70 elliptic
quotients obtained by multiplying three or four of the seven finite
linear factors with their prescribed twists, for each cover. PARI
computed infinite order for all 140 images. These quotient
calculations are exploratory evidence, separate from the Lean
result. [Run](../evidence/logs/EdgeTwoGlobalTorsionQuotients.log)

Kernel logs are in [cubic support](../evidence/logs/EdgeTwoGlobalKummer.lean.log),
[profile sieve](../evidence/logs/EdgeTwoGlobal.lean.log), and
[single-cover reduction](../evidence/logs/EdgeTwoGlobalLift.lean.log).
