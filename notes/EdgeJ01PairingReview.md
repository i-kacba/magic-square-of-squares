# Independent review of the 01 pairing entry

Scope: the claim in [EdgeJ01FisherYan.md](EdgeJ01FisherYan.md) that
$\langle(70,70),(21,21)\rangle_{\rm CT}=1$ on $J_{01}$, hence rank one
and only collision lifts on the 24/25 edge. No author file was changed.

**Verdict.** No defect found. The value $1$ survives four independent
consistency tests of Fisher–Yan type. Two premises stay outside this
review; see the last section.

## Checks that do not reuse the author's construction

- **Classes of the models.** For each matrix $H$ in the pencil log,
  a kernel vector $w$ of $\theta G-H$ gives
  $\xi(\theta)\equiv f'(\theta)/(9\,w^TGw)$ (FY Prop. 2.6(iii)).
  Normalized by the root $0$, the three models give exactly
  $(70,(35+\sqrt{105})/2,22)$, $(21,(483-47\sqrt{105})/2,1)$ and
  $(30,(15+\sqrt{105})/2,22)$. The conjugate embedding fails, so the
  $\sqrt{105}\mapsto+\sqrt{105}$ orientation matters and is right.
  Also $\det(xG-H)=-f/9$ for all three.
- **Anchor field.** The principal minor at the anchor gives $a=-3$.
- **Local constancy (FY §4, first check).** The quartic of
  $\mathcal K_\epsilon$ was rebuilt from $H_\epsilon$ via
  $\operatorname{adj}B=F\,xx^T$. Random $\mathbb Q_v$-points were
  found by `polrootspadic`/`polroots`, kept only when $-t/9$ is a
  local square ($t$ the principal minor on $0,1$; the minor on $2,3$
  always agreed). The symbol $(-3,\gamma_j)_v$ was evaluated for all
  four numerators $\gamma_j$ ($z=e_1,\ldots,e_4$) in the Gamma log.

| place | lifting points | $\gamma_0,\gamma_1$ | $\gamma_2,\gamma_3$ |
| --- | ---: | :---: | :---: |
| $\infty$ | 52 | 0 | 0 |
| 2 | 15 | 0 | 0 |
| 3 | 81 | 0 | 1 |
| 5 | 162 | 0 | 0 |
| 11 | 298 | 0 | 0 |
| 17 | 179 | 1 | 0 |
| 23, 29, 41, 47, 53 | 508 | 0 | 0 |

Every lifting point gave the same symbol, while non-lifting points
gave mixed values. Each $\gamma_j$ sums to $1$. The $\gamma_0$ column
agrees with the author's table place by place.

## Checks that reuse the author's covariant code with new inputs

- **Bilinearity.** Putting $\rho=\epsilon+\eta$ (row 30) in the first
  slot and $\epsilon$ in the third gives $\langle\rho,\eta\rangle$,
  which must equal $\langle\epsilon,\eta\rangle+\langle\eta,\eta\rangle=1$.
  On $\mathcal K_\rho$ all lifting points (2486 at $\infty$, 2, 3, 5,
  11, 17, 23, 29) were constant. The sums were $1$ for all four
  $\gamma_j$, now with contributions at 3 or 17.
- **Another anchor (FY §4, second check).** Negating the first
  rational étale coordinate of the anchor preserves the three
  diagonal quadrics. It maps to the rational point
  $(-16648448367819956688000:-28472960:-45695440:80776129707)$
  on $\mathcal K_\eta$, which lifts over
  $\mathbb Q(\sqrt{697})$, $697=17\cdot41$. With this $P'$ and
  $a'=697$, all 1646 lifting points at
  $\infty$, 2, 3, 5, 7, 11, 17, 23, 29 and 41 were constant. The only
  contribution, for all four $\gamma_j$, is at $41$, a place outside
  $S_0$ forced by $a'$. The sum is again $1$.

## Premises not settled here

- Rank one needs $\dim\operatorname{Sel}_2(J_{01})=5$ from the full
  2-descent in [EdgeOtherJacobians.md](EdgeOtherJacobians.md). It is
  independently confirmed, with a kernel certificate of the global part,
  in [EdgeJ01SelmerAudit.md](EdgeJ01SelmerAudit.md).
- The γ construction is a replay, not a kernel certificate. The
  tests above are the corroboration that Fisher–Yan recommend. They
  do not prove the formula.
- For the edge there is no Lean bridge from a grid with offset
  $\pm24/25$ in either edge pair to `SmoothEdge.SixSquares`. The
  corners have the analogue `grid_corner_numerators`. The disk theorem
  is uniform over $-25<V<25$, so both signs are covered. The remaining
  reduction is the elementary $D_4$ and sign argument of
  [WitnessSmoothEdge.md](WitnessSmoothEdge.md).
- The analytic rank was not computed. `lfungenus2` would need about
  $5\cdot10^7$ coefficients at $N=3^45^47^411^217^2$, and the
  exponent at 2 is unknown to PARI.

The other steps were checked by reading. These are Theorem 4.4 with
$S_0=\{2,3,5,7,11,17,\infty\}$, the trivial place 7, the symbol rules
at 2 and 3, the alternating pairing, the rank count, the infinite
order of the collision divisor from the nonzero log at 43, and the
43-adic disk argument. No issue was found.
