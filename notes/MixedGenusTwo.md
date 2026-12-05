# The two physical residue disks on \(Y^2=XD(X)\)

Put \(f(r)=4r^4-12r^3-15r^2+12r+12\) and
\(D(X)=X^4-16X^3+126X^2+80X+1\). Away from \(r=-1\), the map
\[
 X=\frac{1-r}{1+r},\qquad Y=\frac{4v}{(1+r)^3}
\]
takes the three curves with right-hand sides \((1-r^2)f(r)\),
\(2(1+r)f(r)\), \(2(1-r)f(r)\), respectively, to
\[
 Y^2=XD(X),\qquad Y^2=(1+X)D(X),\qquad Y^2=X(1+X)D(X).
\]
The inverse uses \(r=(1-X)/(1+X)\) and \(v=2Y/(1+X)^3\). These are the
three models in the half-angle report. The proof below uses the first.
[Lean model identities](../lean/MagicSquareResearch/MixedGenusTwo.lean) · [Half-angle report](MixedPairHalf.md)

Write \(C:Y^2=g(X)=XD(X)\), with unique point at infinity \(\infty\),
and \(J=\operatorname{Jac}(C)\). The Jacobian has rational rank one.
There is exactly one rational point in each of the residue disks of
\((0,0)\) and \(\infty\) at 7. The physical square tests \(X,1+X,D(X)\)
restrict an image to these two disks, so they force \(X=0\) on the
affine chart. The Möbius map then gives \(r=1\). The omitted chart value
is \(r=-1\). The physical condition \(t\ne0\) excludes both values.

## The global squareclasses

Use the odd-degree hyperelliptic 2-descent map
\[
 J(\mathbb Q)/2J(\mathbb Q)
 \hookrightarrow
 \ker\bigl(N:(\mathbb Q^\times/\mathbb Q^{\times2})\times
 (K^\times/K^{\times2})\longrightarrow\mathbb Q^\times/\mathbb Q^{\times2}\bigr),
 \qquad K=\mathbb Q[\theta],\quad D(\theta)=0 .
\]
This is the function-evaluation map \((X,X-\theta)\). The same description
holds over completions. A divisor can be moved away from the zeroes and
poles of the functions. At a Weierstrass point the squareclass is evaluated
using the leading term in the local parameter \(Y\). The injective map for
a monic odd-degree model is the standard form of Schaefer's function-
evaluation descent, as in Stoll, *Implementing 2-descent for Jacobians of
hyperelliptic curves*, Acta Arithmetica 98 (2001), 245–277.

For a rational divisor class, write its image as \((\alpha,\beta)\).
The first coordinate has even valuation at every finite prime. For a point
over a finite extension of \(\mathbb Q_p\), a nonintegral \(X\) has even
valuation because the monic term \(X^5\) dominates \(g(X)\). An integral
\(X\) of positive valuation has even valuation because \(D(0)=1\).
An integral unit has valuation zero. For a closed point of any degree, the principal fractional ideal of its abscissa is a square. Taking its ideal norm shows that the absolute value of the rational evaluation is a square. Multiplication with integral divisor multiplicities preserves this property, with the regularized value 1 at the zero branch. [Lean proof](../lean/MagicSquareResearch/MixedDescentNorm.lean)

For the other coordinate, consider a prime of \(K\) where \(\theta\) is
a simple root after reduction. For integral \(X\), either \(X-\theta\)
is a unit or all the other factors of \(g(X)\) are units. In the latter
case \(Y^2=g(X)\) forces the valuation of \(X-\theta\) to be even. In the
nonintegral case \(X-\theta\) has the same even valuation as \(X\).
The Taylor expansion and an integral Bézout identity give this square valuation at every root away from 2, 3 and 37. At 37 it holds when the root reduces away from 11. [Local proof](../lean/MagicSquareResearch/MixedDescentValuations.lean)

Apply the argument in each factor of the finite étale algebra obtained by
composing the point's field with \(K\). Norming to the appropriate local
factor of \(K\) preserves even valuation.

The discriminant of \(g\) is \(-2^{25}3^3 37\). At 3 there is a single
prime of \(K\) of residue degree one. At 37 the reduction of \(D\) has
one double linear root and one simple irreducible quadratic factor.
The prime at the latter has even valuation in \(\beta\).
The [Mumford norm identity](../lean/MagicSquareResearch/MixedKummerNorm.lean) proves that $\alpha N(\beta)$ is a rational square with the regularization above, including multiplicities. It follows by taking the norm of the equation at each closed point and exchanging the two monic resultants. The norm condition and the parity of \(\alpha\) then give even
valuation at the degree-one prime at 37 and at the single prime at 3.
At 2 there are two primes \(\mathfrak p_1,\mathfrak p_2\), each of
ramification index two and residue degree one. Their two valuations
in \(\beta\) have the same parity.

The PARI certificate checks the full class group and unit group with
`bnfcertify`. The class number is one and the unit generators can be
taken to be \(-1,\theta,\eta\), where
\[
 \eta=(5\theta^3-81\theta^2+659\theta+409)/64.
\]
Let \(\pi_i\) be the checked generator of \(\mathfrak p_i\) of norm
\(-2\). Removing even prime valuations and using class number one shows
that \(\beta\) is a product of the classes of \(-1,\theta,\eta,\pi_1\pi_2\).
They have square norm, so \(\alpha=1\) as a squareclass.
[Field and ideal arithmetic](../evidence/MixedGenusTwoRank.gp) · [Global mask and rational squareclass in Lean](../lean/MagicSquareResearch/MixedKummerGlobal.lean)

## The dyadic and real image tests

For each dyadic factor of \(K\), record the valuation modulo two, and
divide out the matching power of \(\pi_i\). A unit is square if and only
if its image in \((\mathcal O_K/\mathfrak p_i^5)^\times\) is square.
A unit root modulo \(\mathfrak p_i^5\) is a Hensel approximation because
\(v_{\mathfrak p_i}(2)=2\). PARI's ideal star and discrete logarithm compute
the unit group quotient by squares. For the \(\mathbb Q_2\) factor use
the valuation parity and the odd unit modulo 8.

The local Kummer image has dimension four. The local quartic has two
irreducible quadratic factors, as verified by the two completions of
degree two. Together with 0 and infinity the branch orbits have sizes
\(2,2,1,1\). The even-subset description modulo complement gives
\(\lvert J(\mathbb Q_2)[2]\rvert=4\). A sufficiently small open subgroup
of \(J(\mathbb Q_2)\) is isomorphic by its logarithm to
\(\mathbb Z_2^2\). The kernel-cokernel sequence for multiplication by 2
on this open subgroup and its finite quotient gives
\(\lvert J(\mathbb Q_2)/2J(\mathbb Q_2)\rvert
=4\,\lvert J(\mathbb Q_2)[2]\rvert=16\).

The four independent classes checked by the certificate come from these divisors.

1. \(T=[(0,0)-\infty]\) has evaluation \((1,-\theta)\).
2. The point with \(X=-124\) exists over \(\mathbb Q_2\) by the square
   criterion for \(g(-124)\). Use its class relative to infinity.
3. For the first lifted quadratic factor \(F\) of \(D=FG\), use the
   sum of its two Weierstrass points minus \(2\infty\). The rational
   component is \(F(0)\). At a root of \(G\) the other coordinate is
   \(F(\theta)\). At a root of \(F\) it is \(-\theta G(\theta)\) modulo
   squares, since the two evaluations in this component multiply
   to \(g'(\theta)(\theta'-\theta)=-\theta G(\theta)F'(\theta)^2\).
   The integer approximations in the certificate have product congruent
   to \(D\) modulo \(2^{20}\). The resultant has valuation 4, so
   factor Hensel lifting gives the two exact monic factors congruent
   to the approximations modulo \(2^{16}\). The completion
   assignments and evaluations are stable at this precision.
4. For \(u=X^2-30X-23\) in \(\mathbb Q_2[X]\), put \(R=g\bmod u\).
   Its trace and norm are \(16921152,-236297216\). The certificate
   gives a Hensel approximation to a square root \(k\) of the norm
   with \(\operatorname{Tr}(R)+2k\) a nonzero square in \(\mathbb Q_2\).
   For \(k_0=751456\), the error has valuation 27 and \(2k_0\) has valuation 6.
   Hensel lifting gives \(v_2(k-k_0)=21\), so the trace test at valuation 8 is stable.
   Then
   \((R+k)^2=R(\operatorname{Tr}(R)+2k)\) in \(\mathbb Q_2[X]/u\).
   This gives a local divisor with Mumford \(u\) and evaluation
   \((u(0),u(\theta))\).

The global classes that remain after the dyadic test are generated by
\(-1,\theta,\eta\). At the real place the two real roots of \(D\) are
negative, since \(D(X)=X^2((X-8)^2+62)+80X+1>0\) for \(X\ge0\).
On \(C(\mathbb R)\), every finite non-Weierstrass abscissa is strictly
larger than the smaller root \(\theta_1\). Hence evaluation at that
root is positive on real points, and conjugate pairs contribute positive
norms. Use a moved divisor to avoid the branch points. Positive norm
then forces positivity at the other real embedding too. The certificate
checks these signs, leaving exactly the four candidates generated
by \(-\theta,\eta\). The rational \(2\)-torsion has order two by
irreducibility of \(D\), so the rational rank is at most one.

The Jacobian orders used for the torsion bound are \(32,40,348\) at
\(5,7,17\), respectively. Prime-to-characteristic specialization with
5 and 17 bounds the full rational torsion order by four. The class \(T\)
has nonzero dyadic evaluation, so it has no rational half. The torsion
therefore has order two. The rational Mumford divisor
\[
 P=[X^2-6X+1,\,22X-2]
\]
has dyadic evaluation independent of \(T\). The certificate checks both
the Mumford remainder equation and the independence. Thus \(P\) has
infinite order and the rank is exactly one.
[Dyadic image and rank certificate](../evidence/MixedGenusTwoRank.gp)

## Chabauty in the two disks at 7

The reduction at 7 is smooth. The physical tests over \(\mathbb Q\)
require \(X,1+X,D(X)\) to be squares. If \(X=A/B\) in lowest terms, the
integer quantities \(AB,B^2+AB,B^4D(A/B)\) are squares by denominator
clearing. Modulo 7 the three tests force \(A=0\) or \(B=0\). For \(B\ne0\)
the first two tests allow \(X=0,1\), and \(D(1)=192\equiv3\bmod7\) rules
out 1. In the affine case with \(A=0\bmod7\), \(Y\) also reduces to zero.
With \(B=0\bmod7\) the point reduces to \(\infty\) in the odd-degree model.
[Lean residue sieve](../lean/MagicSquareResearch/MixedGenusTwo.lean)

Since \(\lvert J(\mathbb F_7)\rvert=40\), \(40P\) belongs to the kernel
of reduction. Compute its abelian logarithm by translating the
integration endpoints to the regular degree-two chart of \(P\).
The exact rational Cantor computation gives the following reductions
modulo 49.
\[
 P=[X^2+43X+1,\,22X+47],\qquad
 41P=[X^2+15X+8,\,29X+5].
\]
Both divisors reduce to the same pair of distinct points
\((4,2),(2,0)\) at 7. At \((4,2)\) use \(X\) as local parameter. The
\(X\)-coordinates are 32 and 11 modulo 49, so their difference divided
by 7 is \(-3\). At \((2,0)\) use \(Y\), since \(g'(2)=1\bmod7\).
The \(Y\)-coordinates are 14 and 35 modulo 49, giving difference
divided by 7 equal to 3. For the differential basis
\((dX/(2Y),X\,dX/(2Y))\) this gives
\[
 \frac{\log(40P)}{7}\equiv
 (1,4)+3(1,2)=(4,3)\pmod7.
\]
The first contribution is \((-3)/(2\cdot2)=1\bmod7\).
The calculation integrates regular local differentials between
congruent points in each disk. The first-order terms determine
the result modulo 49.
[Cantor and logarithm arithmetic](../evidence/MixedGenusTwoRank.gp)

The logarithms of all rational divisors in the reduction kernel lie
on the \(\mathbb Q_7\)-line spanned by \(\log(40P)\), since the rank is
one and the logarithm kills torsion. Its annihilator has an integral
generator \((a+bX)dX/(2Y)\) with both \(a\) and \(b\) units, because
both coordinates of the logarithm direction are nonzero modulo 7.
At zero, \(dX/(2Y)=dY/g'(X)\) has unit coefficient in the parameter
\(Y\), and \(X\,dX/(2Y)\) vanishes there. At infinity use
\(z=X^2/Y\). Writing \(v=1/X\) gives
\(z^2=v/(1-16v+126v^2+80v^3+v^4)\). The relation determines
\(v=z^2+O(z^4)\) integrally and
\(X\,dX/(2Y)=-z\,dv/(2v)\) has unit leading coefficient \(-1\).
The other differential vanishes there. The annihilator therefore
has a unit leading coefficient in both disks.

For a second rational point in either disk, integrate from its rational
center, using \(Y\) or \(z\) as appropriate. The point difference lies
in the Jacobian reduction kernel and the integral of the annihilator
must vanish. For a nonzero parameter \(q\in7\mathbb Z_7\) the integral is
\(c_0 q+\sum_{j\ge2}c_{j-1}q^j/j\), with \(c_0\) a unit and all
\(c_i\) integral. Every higher term has valuation strictly greater
than \(v_7(q)\) since \(jv_7(q)-v_7(j)>v_7(q)\) for \(j\ge2\).
The integral can vanish only at the center. This proves uniqueness in
both disks and the claimed exclusion.

## Verification interface

`MixedGenusTwoRank.gp` verifies the field and ideal arithmetic,
the local image vectors, the rational divisor, the reduction orders,
and the exact Cantor computation. The descent and Chabauty arguments
above use the classical Jacobian theorems over \(\mathbb Q\) and
\(\mathbb Q_p\). Lean checks the three model identities and the denominator-clearing sieve. It also constructs the Kummer map on the affine ideal class group and proves that every rational class lies in one of $2J,T+2J,P+2J,T+P+2J$. Height descent gives finite generation. The [anchor periods](../lean/MagicSquareResearch/MixedAbelAnchor.lean) divided by seven have residues $(1,6)$. A principal multiple gives one rational function for the three disk expansions. The global trace identity at each logarithm truncation implies reciprocity for the local integrals. Lean proves `disk_uniqueness` and `common_squares_iff` without a geometric hypothesis. [Affine descent](../lean/MagicSquareResearch/MixedKummerPicardDescent.lean) · [Height descent](../lean/MagicSquareResearch/MixedMordellWeilFinite.lean) · [Residue proof](MixedAbelRelation.md) · [Final Lean theorem](../lean/MagicSquareResearch/MixedGenusTwoComplete.lean) · [Kernel log](../evidence/logs/MixedGenusTwoComplete.log)

An independent calculation used Hilbert symbols for the descent and integrated both differentials to precision \(7^{12}\). It recovered four Selmer classes, the direction \((4,3)\bmod 7\), and the same direction from doubling. The Lean disk calculation uses \(q=Y/X^3\) at infinity. Its ratio to \(z=X^2/Y\) is \(1-16/X+126/X^2+80/X^3+1/X^4\), a unit with constant term one. [Independent PARI replay](../evidence/logs/MixedGenusTwoIndependent.log) · [Lean disk calculation](../lean/MagicSquareResearch/MixedChabautyDisk.lean)

[Arithmetic certificate](../evidence/MixedGenusTwoRank.gp) · [Lean integration](../lean/MagicSquareResearch/MixedGenusTwoComplete.lean)

