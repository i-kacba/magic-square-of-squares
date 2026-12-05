# Independent audit of the full 2-descent on 01

Scope: the bound $\dim\operatorname{Sel}_2(J_{01})\le5$ from
[EdgeOtherJacobians.md](EdgeOtherJacobians.md#the-remaining-01-rank-premise)
and [EdgeOtherJacobiansFullTwo.lean](../lean/MagicSquareResearch/EdgeOtherJacobiansFullTwo.lean). No
author file was changed.

**Result.** An independent computation gives
$\dim\operatorname{Sel}_2(J_{01})=5$, with
$$
\operatorname{Sel}_2(J_{01})=\langle T_A,\,T_B,\,[(1,3)-\infty],\,(70,70),\,(21,21)\rangle .
$$
Here $T_A,T_B$ are the rational 2-torsion classes. The lifts of
$(70,70)$ and $(21,21)$ are the rows of
[EdgeJ01SecondDescent.md](EdgeJ01SecondDescent.md). No gap was found. The
bound depends only on standard descent theory and two certified computations,
listed at the end.

## Setting

The model is $W^2=F(Z)=Z(Z^2-A)(Z^2-B)$ with
$A=462^2\cdot105$ and $B=240^2\cdot385$. It has odd degree, so
$H^1(\mathbb Q,J[2])=\ker\bigl(N:L^\times/L^{\times2}\to\mathbb Q^\times/\mathbb Q^{\times2}\bigr)$
with $L=\mathbb Q\times\mathbb Q(\sqrt{105})\times\mathbb Q(\sqrt{385})$.
The descent map is $Z-\theta$. The discriminant of $F$ is supported on
$S=\{2,3,5,7,11,17\}$. Hence $\operatorname{Sel}_2\subset L(S,2)\cap\ker N$,
cut out by the local images at $S\cup\{\infty\}$.

## Independent recomputation in PARI

[EdgeJ01SelmerAudit.gp](../evidence/EdgeJ01SelmerAudit.gp) shares no code or
local rules with the author's certificate.

- **Global group.** `bnfinit` and `bnfcertify` give class groups
  $C_2$ for both fields, with the GRH removed. The S-class groups are
  trivial. `bnfunits` gives generators matching the author's list up to
  unit factors. Hence $\dim L(S,2)=7+9+10=26$.
- **Local coordinates.** At each place above $v$, a class is read off from
  `nfhilbert` symbols against a local basis. The basis is selected and
  certified by requiring a Hilbert matrix of full rank $m_w$. Here $m_w=3$
  for the split primes over 2 and $2$ otherwise. No hand-coded square-class
  rule is used.
- **Local images.** Generators are random rational points $P-\infty$ and
  random degree-two divisors over $\mathbb Q_v$ with irreducible $u$. The
  latter are tested with `nfislocalpower` or real signs. No 2-torsion is
  used.
  - Each image is spanned until it reaches
    $\dim J(\mathbb Q_v)[2]+2[v=2]$, or $\dim J(\mathbb R)[2]-2$ at the
    real place. Here $\dim J(\mathbb Q_v)[2]$ is the number of factors of
    $F$ over $\mathbb Q_v$ minus one.
  - The target is reached at every place:

| $v$ | $\infty$ | 2 | 3 | 5 | 7 | 11 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| image dimension | 2 | 6 | 3 | 2 | 2 | 2 | 2 |
| degree-1, degree-2 generators | 1, 1 | 5, 1 | 3, 0 | 2, 0 | 2, 0 | 2, 0 | 1, 1 |

- **Rank.** The norm condition and the local conditions have rank $21$
  on the 26 columns, so the dimension is $5$. The classes
  $T_A,T_B$ come from the explicit Weierstrass rule. The classes
  $[(1,3)-\infty]=(4620,4620-\theta_1,4620-\theta_2)$, $(70,70)$,
  $(21,21)$ and $(30,30)$ all lie in this space. The first five span it, and
  $T_0+T_A+T_B$ is trivial as a check.
- **Size of S.** Adding the good prime 13 gives
  $\dim L(S,2)=30$ and a local image of dimension 3 at 13. The rank is
  $25$, and the dimension is again $5$.

[Run log](../evidence/logs/EdgeJ01SelmerAudit.log) ·
[Run with 13](../evidence/logs/EdgeJ01SelmerAuditExtra.log)

## Kernel certificate for the global part

The author's Lean certificate covers the local codes and the final rank. It
treats completeness of $L(S,2)$ as classical, relying on a replayed PARI log.
[EdgeJ01SelmerAuditGlobal.lean](../lean/MagicSquareResearch/EdgeJ01SelmerAuditGlobal.lean) certifies the
finite part of that argument for the author's generator lists.

- `generators_are_integral_S_units`. All 15 non-unit generators lie in
  $\mathbb Z[(1+\sqrt D)/2]$, and their norms are S-units, so they are
  S-units.
- `valuation_tables`. These are the valuation vectors at all primes above
  $S$. Split primes use independent roots of $D$ modulo $2^{48}$ and
  $3^{30}$, with a precision check. Ramified and inert primes are
  certified by $p\Vert D$ and by Euler's criterion.
- `index_two`. Both valuation matrices have determinant $2$.
- `no_norm_two`. A principal prime over 2 would give
  $u^2-Dv^2=\pm8$ with $5\mid D$, which is impossible mod 5.
- `unit_inputs`. The units have norm one, and $(a\pm1)/2$ is not a rational
  square, so neither unit is a square.
- `local_dimensions`. The local 2-torsion dimensions give the targets
  $6,3,2,2,2,2$.

Classical glue then completes the global part:

- The generated lattice has index 2 and misses $e_{\mathfrak p_2}$, so it
  is the full S-unit valuation lattice.
- With Dirichlet's theorem, the listed elements generate
  $\mathcal O_S^\times/\mathcal O_S^{\times2}$.
- Minkowski's bound $\sqrt{|d_K|}/2<10$ puts all class generators above
  $\{2,3,5,7\}\subset S$, so $\operatorname{Cl}_S=0$ and
  $K(S,2)=\mathcal O_S^\times/\mathcal O_S^{\times2}$.

[Kernel audit](../evidence/logs/EdgeJ01SelmerAuditGlobal.lean.log)

## Inputs that remain classical

- The odd-degree descent theory: the identification of
  $H^1(\mathbb Q,J[2])$, the unramified image at odd good primes, and the
  formula for $\dim J(\mathbb Q_v)/2J(\mathbb Q_v)$.
- Dirichlet's unit theorem and Minkowski's bound.
- The local square classes are computed twice. One computation is the
  author's kernel-checked hand rules, the other PARI's `nfhilbert` and
  `nfislocalpower`. Both give rank 21 and the same image dimensions.
