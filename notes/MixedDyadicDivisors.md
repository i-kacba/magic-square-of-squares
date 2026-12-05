# Four dyadic divisors on the mixed genus-two curve

Let $D=X^4-16X^3+126X^2+80X+1$, $g=XD$, and take infinity as the base point on $Y^2=g(X)$. All coefficients of the following Mumford pairs lie in `ℚ_[2]`. Each pair has monic first polynomial of degree at most two, a second polynomial of strictly smaller degree, and $U\mid V^2-g$.

| Mumford pair $(U,V)$ | At 0 | At a root $z$ of $G$ | At a root $z$ of $F$ |
|---|---|---|---|
| $(X,0)$ | $1$ | $-z$ | $-z$ |
| $(X+124,y)$ | $-124$ | $-124-z$ | $-124-z$ |
| $(F,0)$ | $F(0)$ | $F(z)$ | $-zG(z)$ |
| $(u,(R+k)/s)$ | $-23$ | $u(z)$ | $u(z)$ |

Entries represent nonzero elements modulo squares. All four entries at 0 are squares. The field order in the table matches the order of the formulas in the PARI certificate. Write $u=X^2-30X-23$ and $R=537248X+401856$.

## The two ordinary divisors

At $-124$ the ordinate satisfies $y^2=-33337997308=4(1-8\cdot1041812416)$. For the quadratic divisor, Hensel at 1 gives an odd dyadic integer $t$ satisfying $32768t^2+23483t+4209=0$. Thus
\[
k=751456+2^{21}t,\qquad k^2=-236297216,\qquad
16921152+2k=256(1+8(8996+2048t))=s^2\ne0.
\]
The correction to $k$ has valuation exactly 21. Modulo $u$, the identities $g=R$ and $R^2-16921152R-236297216=0$ give $((R+k)/s)^2=g$. The module proves polynomial divisibility by exhibiting its quotient. The two geometric points have distinct abscissae $x,30-x$. Both ordinates are obtained by evaluating the same linear polynomial. Their product of values of $X-z$ is $u(z)$. This also follows over the base field from the quadratic resultant.

## The Weierstrass pair and regularization

The construction lifts the constant term $b=959929+2^{20}t$ of the first factor to an exact root of the sextic resolvent. Back substitution in the integral coefficients gives monic quadratics $F,G$ with $FG=D$, congruent modulo $2^{16}$ to $X^2+193142X+959929$ and $X^2+855418X+774281$. Both constant terms agree modulo $2^{20}$. The two exact quadratics are irreducible. Their discriminants divided by $8^2$ and $32^2$, respectively, reduce to 6 and 7 modulo 8, both nonsquares. The same test with discriminant $992=4^2\cdot62$ proves irreducibility of $u$.

At a branch root $z$, let $B_z(X)=(g(X)-g(z))/(X-z)$. Then $(X-z)/Y^2=1/B_z(X)$ wherever $Y\ne0$, and the regularized value $1/g'(z)$ represents the class of $g'(z)$. A polynomial Bézout identity for $g,g'$ proves every branch root simple. For $F=X^2+aX+b$, the other point above its roots has abscissa $z'=-a-z$. At $z$ the pair therefore has value
\[
g'(z)(z'-z)=-zG(z)(2z+a)^2.
\]
The factor being removed is a nonzero square in the same quadratic field. At infinity, multiplying $X-z$ by $(X^2/Y)^2$ gives a rational function regular at $1/X=0$, with value 1.

## Formal interface and remaining comparisons

`Factors.localRows` gives the four rows in the product of the actual unit groups modulo squares for `ℚ_[2]`, `AdjoinRoot G`, and `AdjoinRoot F`. `Factors.rational_component` proves that every first component is the identity. `Factors.splitQuartic` identifies the quotient by $D$ with the product of the two quadratic quotient fields through the Chinese remainder theorem. The supporting constructions are in [Lift](../lean/MagicSquareResearch/MixedDyadicDivisorsLift.lean), [Mumford pairs](../lean/MagicSquareResearch/MixedDyadicDivisors.lean), [factorization](../lean/MagicSquareResearch/MixedDyadicDivisorsFactors.lean), [quadratic fields](../lean/MagicSquareResearch/MixedDyadicDivisorsFields.lean), [function evaluations](../lean/MagicSquareResearch/MixedDyadicDivisorsEvaluation.lean), and [squareclasses](../lean/MagicSquareResearch/MixedDyadicDivisorsRows.lean).

A comparison with the abstract Jacobian still needs the passage from Mumford divisor classes to $J(\mathbb Q_2)$ and Schaefer's function-evaluation homomorphism on $J(\mathbb Q_2)/2J(\mathbb Q_2)$. Comparing these squareclasses with the bit masks requires identifying the two quotient fields with the labeled completions of the global quartic and proving the unit characters implemented by PARI's `ideallog` modulo $\mathfrak p_i^5$. The exact evaluation formulas and rational components are formalized here. The eight coordinates from the two quadratic fields are computed by [the GP certificate](../evidence/MixedGenusTwoRank.gp). The order of the local quotient and the global descent and 7-adic Chabauty steps are separate inputs to disk uniqueness.

