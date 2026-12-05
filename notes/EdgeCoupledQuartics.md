# The coupled diagonal quartics at the edge 24/25

The collision has $(R,S,U)=(\pm1,\pm2,\pm2)$, with independent signs.
The coupled equations have exactly these eight points with $R^4=1$.
There is no rational point with $R=0$ or at projective infinity.

## The common denominator

Write $R=A/D$, $S=B/D$, $U=C/D$ in lowest terms with $D>0$.
The fact that the three reduced denominators coincide follows directly
from the equations. If $v_p(R)<0$, the valuation of
$77R^4+3$ is $v_p(77)+4v_p(R)$.
The coefficients 77 and 5 are squarefree. Comparing with $5S^4$
shows $v_p(77)=v_p(5)$ and $v_p(R)=v_p(S)$. The reverse implication
uses $77R^4=5S^4-3$. The second equation gives the same conclusion
for $U$. This argument also excludes $5,7,11,17$ from $D$.

Reducing the homogeneous equations at any prime $p\mid D$ shows
\[
  77=5(B/A)^4,\qquad 17=5(C/A)^4\quad\text{in }\mathbb F_p,
\]
where the displayed residues are nonzero. On the exact edge cover
every denominator prime additionally satisfies $p\equiv1\bmod8$.
To see this, reduce the three factors at the roots $5049,-2499,49$
after multiplication by $D^4$. Their prescribed classes imply that
$-1309\cdot935$, $1309\cdot238$, and $1309\cdot35$ are squares in
$\mathbb F_p$. The quartic identities imply that $5\cdot77$ and
$5\cdot17$ are squares there. Cancelling squares yields successively
that 11, 2, 35, and $-1$ are squares. The factor at $-99$, whose class
is 22, excludes $p=2$ by valuation. The two supplementary laws
then give the claimed congruence.

A noncolliding edge point needs $D>1$. In fact $49<1309R^4<5049$
gives $0<|R|<2$, so an integral $R$ has $R^4=1$. The conditions above
apply at every denominator prime, irrespective of the height.

The first recovered test gives a further written consequence. Set
$m=1309A^4$ and $Y=6545(ABC)^2$. The cubic gives $|y|=Y/D^6$.
Both $50\pm(t^2-247401)/|y|$ are squares, since their product is
$4v^2\ne0$ and the first test supplies one of them. Multiplying the
version with the plus sign by $(DY)^2$ gives the integer square
$Y(50YD^2+m^2-247401D^8)$. Modulo $p\mid D$ this is $Ym^2$, so
6545 is a square in the residue field. The square classes of 11,
$5\cdot7$, and $5\cdot17$ already obtained then imply that 5, 7,
and 17 are individually squares. This last use of the first test is
an argument in prose. The residue conditions admit $p=1409$, with
fourth-power roots 55 and 43 and square roots 249, 362, 84 and 342
of $5,7,11,17$ respectively.

## Quotients of the fourth-power cover

The projective fiber product is the smooth intersection of two diagonal
quartics in $\mathbb P^3$. Smoothness follows from the Jacobian and the
nonzero determinant $77\cdot63-17\cdot3=4800$. Its genus is 33 by
adjunction. Forgetting one of its four coordinates gives the four
diagonal plane quartics with coefficient triples
\[
(77,3,-5),\quad (17,63,-5),\quad (17,60,-77),\quad (1,20,-21).
\]
The last two use the normalization $S/2,U/2$. Each plane quartic has
three elliptic quotients up to isogeny, from the three sign involutions.
The induced maps on differentials have distinct characters, so their
Jacobians are isogenous to the respective three elliptic factors.

On $a x^4+b=c z^4$ the map
\[
X=ac x^2,\qquad Y=ac^2xz^2,\qquad Y^2=X^3+(abc^2)X
\]
gives the needed elliptic factor. In the first two plane quartics the
collision image has a nonintegral $X$ on two factors, with denominator 4.
On the remaining factor $X(2P)$ has denominator 16. In the third and
fourth plane quartics two factors have denominator 4 at $X(2P)$.
The middle factors have denominators 1478094916 and 3020644 at $X(4P)$,
respectively. These are integral short Weierstrass models, so
Lutz–Nagell proves infinite order in all twelve cases. Each plane
quartic therefore has Jacobian rank at least its genus 3. For the two
second doublings the intermediate abscissae are 2209 and 121, with
$X(X^2+B)\ne0$ in both cases. Classical
Chabauty with a rank bound below the genus cannot use any of these four
Jacobians. PARI returned ranks $(1,2,3)$, $(1,2,3)$, $(3,3,1)$,
and $(2,2,2)$ on the four triples, respectively. These computations
are recorded separately from the Lean arithmetic. [PARI run](../evidence/logs/EdgeCoupledQuarticsRanks.log)

Over $\mathbb Q(i)$ the full cover is abelian of exponent four. Among
the cyclic order-four quotients there are twelve genus-one quotients
and six genus-two quotients. The four order-four quotients with all
four branches fully ramified have genus three, with a common genus-one
quadratic subquotient and a new two-dimensional part each. The
remaining order-four quotients have genus zero. This accounts for
the dimension $33=1+12+12+8$. An effective rank argument on the full
cover still needs bounds on the higher-dimensional factors and a
rational-point certificate. The results here leave open rational
points with $R^4\ne1$ satisfying the full three tests.

## Formal results

- [Common denominator and collision](../lean/MagicSquareResearch/EdgeCoupledQuartics.lean)
- [Exact edge restrictions on denominator primes](../lean/MagicSquareResearch/EdgeCoupledQuarticsCover.lean)
- [Elliptic maps and nonintegral abscissae](../lean/MagicSquareResearch/EdgeCoupledQuarticsQuotients.lean)

The algebra and finite rational arithmetic are checked in Lean.
Adjunction, the Jacobian decomposition and Lutz–Nagell are used in
the written argument.

[Kernel denominator audit](../evidence/logs/EdgeCoupledQuartics.lean.log) ·
[Kernel exact-cover audit](../evidence/logs/EdgeCoupledQuarticsCover.lean.log) ·
[Kernel quotient audit](../evidence/logs/EdgeCoupledQuarticsQuotients.lean.log)
