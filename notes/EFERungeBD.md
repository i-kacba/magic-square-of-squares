# Runge functions for the B and D phase curves

The exact boundary sieve excludes the physical prime lifts of all sixteen
signed determinants for patterns B and D. The hypotheses are
$N(a)=p$, $N(c)=r$, with $p,r$ distinct odd rational primes, and
$x=(a/\bar a)^2$, $y=(c/\bar c)^2$. The middle generator is only needed
when transferring the signed determinant back to the offset layout.
[Determinant model](../lean/MagicSquareResearch/EFEPhaseBoundary.lean) · [Layout bridge](../lean/MagicSquareResearch/EFEFullPrime.lean)

## Four presentations

Write $h=H/(x^k y)$, with $k=3$ for B and $k=4$ for D. Let $H_j$ denote
the coefficient of $x^j$ in $H$. For B use

\[
\begin{aligned}
H_0&=6(1+sy^2), & H_1&=8st(1+sy^2)+12stv y,\\
H_2&=-4s+16v y-16y^2, & H_3&=-3t(4s+1)(1+y^2).
\end{aligned}
\]

For D put $a_0=16(2-v)$ and use

\[
\begin{aligned}
H_0&=a_0(v+2sy^2), & H_1&=-8(2-v)tv y,\\
H_2&=4(s+y^2), & H_3&=-t(a_0+sv)y,\\
H_4&=a_0(sv+2)(1+y^2).
\end{aligned}
\]

In both cases $H_{2k-j}=y^2H_j(1/y)$. With the explicit Laurent quotients
$Q_x,Q_y$, the functions $h-FQ_x$ and $h-FQ_y$ have no negative exponent
in $x$ and $y$, respectively. Simultaneous inversion gives the other two
presentations. Lean checks the signed support and evaluation identities.
[Explicit quotients](../lean/MagicSquareResearch/EFERungeBDExplicit.lean) · [Axiom audit](../evidence/logs/EFERungeBDExplicitLean.log)

The Laurent class is nonconstant. For B, $H-wx^3 y$ has $x$-width six
and $F$ has $x$-width eight. Over the Laurent coefficient domain in $y$,
widths add under multiplication. For D the widths equal eight and the lower
$x$-degree in both polynomials is zero, so a quotient would depend only on
$y$. At $x$-degree zero it would have to be $a_0$, whereas at $x$-degree
eight it would have to be $-a_0/y^2$. The geometric irreducibility result
therefore implies that every torus fiber of $h$ is finite.
The points $(1,1)$ and $(-1,1)$ also distinguish the Runge value for each sign triple.
[Nonconstancy in Lean](../lean/MagicSquareResearch/EFERungeBDNonconstant.lean) · [B/D geometry](EFEPhaseGeometry.md)

Distinct prime norms keep the finite places that can see nonzero valuations
of $x$ and $y$ disjoint. One presentation is integral at each finite place,
so $h$ is a Gaussian integer. The integer coefficients and reciprocal
symmetry make it real on $|x|=|y|=1$, hence $h=w\in\mathbb Z$. The sums of
absolute coefficients are $182,170$ for B at $s=+1,-1$, and $258,542,190,738$
for D at $(s,v)=(+,+),(+,-),(-,+),(-,-)$. For every Laurent monomial $z$
evaluated at the physical phases, $z\equiv1\pmod8$ in $\mathbb Z_2[i]$.
The difference $z+z^{-1}-2=(z-1)^2/z$ is divisible by 64.
Thus $|w|\le\|h\|_1$ and $w\equiv h(1,1)\pmod{64}$.
[Integral bound](../lean/MagicSquareResearch/EFERungeBDPhysical.lean) · [Dyadic identity](../lean/MagicSquareResearch/EFERungeDyadicSums.lean)

## Boundary sieve

At the split component modulo $p^2$ killing $a^2$, $x=0$ and $y$ is a unit.
Evaluate the determinant and the $x$-nonnegative presentation there. At
the component modulo $r^2$ killing $c^2$, use $y=0$ and $x$ a unit instead.
The resulting integer tests are $p^2\mid P(w)$ and $r^2\mid R(w)$.

- B has $P(w)=(w-44tv)^2+484$ for $s=1$, and replaces $+484$ with $-64$
  for $s=-1$. Put $A=4w-60tv$, $B_0=v(140-3s)$,
  $C_0=8stv(21+12s)$. Then
  $R(w)=4A^3-2stB_0^3-C_0^3-6stAB_0C_0$.
- D has $P(w)=2svw^2+K^2$, where $K=15,241,79,49$ in the respective
  $(s,v)=(+,+),(+,-),(-,+),(-,-)$ cases. With
  $E=a_0-8s(2-v)v+7sv$ and $G_0=-s a_0+56(2-v)v+v-4$, use
  $R(w)=(w^2+2sEG_0)^2+s(E^2-sG_0^2)^2$.

The first test leaves eight triples of signs, value and possible $p$.
For each, the second test has no prime square divisor with prime
$1\bmod4$. An odd prime which is a Gaussian norm is $1\bmod4$.
[Boundary replay](../evidence/EFERungeBDBoundary.py) · [All values and survivors](../evidence/logs/EFERungeBDBoundary.log) · [Integer factor lists](../evidence/logs/EFERungeBDMakeTable.log)

| Pattern | $(s,t,v)$ | $w$ | $p$ | $R(w)$ |
| --- | --- | ---: | ---: | ---: |
| B | $(-,+,+)$ | 2 | 5 | 8871582 |
| B | $(-,+,-)$ | 114 | 5 | 511454306 |
| B | $(-,-,+)$ | 14 | 5 | -7144094 |
| B | $(-,-,-)$ | -98 | 5 | -335237218 |
| D | $(+,+,+)$ | 30 | 5 | 5348836 |
| D | $(+,+,-)$ | 482 | 241 | 43441104292 |
| D | $(+,-,+)$ | -190 | 5 | 1385892836 |
| D | $(+,-,+)$ | 130 | 5 | 325668836 |

The two modular evaluations keep the same global $w$ and the same
sign choices. Thus the sieve reaches the actual B/D columns through
the common-denominator determinant and `exact_frame`. The two exported
theorems use only `propext`, `Classical.choice` and `Quot.sound`.
[Physical phases](../lean/MagicSquareResearch/EFEPhaseTorus.lean) · [Physical layout theorem](../lean/MagicSquareResearch/EFERungeBDElimination.lean) · [Kernel audit](../evidence/logs/EFERungeBDElimination.log)

The independent full-resultant replay gives nonzero projection polynomials
in both coordinates at all 153 bounded values. It finds empty sets of
physical phase roots on both projections.
[Full B replay](../evidence/logs/EFERungeBDExplicitB.log) · [Full D replay](../evidence/logs/EFERungeBDExplicitD.log)
