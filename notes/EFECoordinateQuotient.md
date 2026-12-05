# The genus-three quotient of the A(+++) EFE curve

Let \(K=\mathbb Q(i)\), \(\mathbb T=\{z\in K^\times:z\bar z=1\}\) and \(P(w,u)=0\) be the smooth \((4,3)\) projection for the saturated \(A(+,+,+)\) determinant. For Gaussian generators \(a,c\) this projection has \(w=(a/\bar a)^4\) and \(u=(ac/\overline{ac})^2\). The split curve has genus six, as shown in [EFECoordinateGenus](EFECoordinateGenus.md).

**Results.** The reciprocal quotient is a smooth plane quartic over \(\mathbb Q\), with an explicit square test for each step of the lift. The Jacobian is absolutely simple by good reduction at \(7\), excluding all further involutions and all maps to curves of genus one or two. Any admissible lift reduces to one of two specified points at \(7\). The bounded rational-point scan gives no lift in its stated range. The rational Mordell–Weil rank is at least three by [the exact bitangent descent](EFECoordinateRank.md). The rational logarithms span the 7-adic Lie algebra of the Jacobian. The two disks remain necessary for any admissible lift.

## Descent and invariant model

The descent on the split curve is complex conjugation followed by simultaneous inversion \(\iota:(w,u)\mapsto(1/w,1/u)\). Use Cayley coordinates
\[
m=\frac{w-1}{i(w+1)},\qquad n=\frac{u-1}{i(u+1)}.
\]
They are rational on its norm-one \(\mathbb Q\)-form. The geometric involution \(\iota\) becomes \((m,n)\mapsto(-m,-n)\). Substituting \(w=(1+im)/(1-im)\), \(u=(1+in)/(1-in)\) into \(P\), clearing the two denominators with powers \(4,3\) and dividing by \(2i\), gives
\[
Q(m,n)=5m^4n^3-7m^4n+2m^3n^2-6m^3+4m^2n^3+4m^2n
       +10mn^2+2m-9n^3+3n.
\]
Under \(\iota\), \(Q\) changes sign. Projective invariants are \([X:Y:Z]=[m:n:m^2n]\), since all three entries acquire the same sign. The quotient equation is
\[
F(X,Y,Z)=5YZ^3+(4Y^2+2XY-7X^2)Z^2
 +(-9Y^3+10XY^2+4X^2Y-6X^3)Z+3X^2Y^2+2X^3Y=0.
\]
The identity \(F(m,n,m^2n)=m^2nQ(m,n)\) proves containment. On \(XYZ\ne0\) the invariant ratios are \(m^2=Z/Y\) and \(n/m=Y/X\), which generate the invariant function field. The geometric fixed points of \(\iota\) are exactly \((w,u)=(1,1),(-1,1)\). At the other two fixed points of the ambient action, \(P(1,-1)=-18\) and \(P(-1,-1)=10\). Riemann–Hurwitz gives quotient genus three. An irreducible plane image of degree at most three would have geometric genus at most one. Hence the image has degree four and equals the projective curve \(F=0\). Its arithmetic genus is three, so the quartic is geometrically smooth. The quotient equation itself has rational coefficients in either split or descended interpretation.

## Exact lift tests

For odd prime \(N(a)\), \(w=\pm1\) is impossible. It would make \(a/\bar a\) a root of unity in \(K\), hence one of \(\{\pm1,\pm i\}\). Then \(a\) lies on an axis or diagonal and has square norm or twice square norm. Also \(u=\pm1\) is impossible by [EFESaturatedAxes](../lean/MagicSquareResearch/EFESaturatedAxes.lean) for distinct odd prime norms. Thus every admissible lift uses \(XYZ\ne0\). On that chart:

1. A rational quotient point lifts to the descended \((w,u)\) torus exactly when \(Z/Y=m^2\) for \(m\in\mathbb Q^\times\). Set \(n=mY/X\) and take the two Cayley inverses. The two signs are simultaneous inversion. A square only in \(K\) of the form \(m^2=-d^2\), \(d\in\mathbb Q^\times\), would give a nonrational Cayley coordinate and fails the norm-one descent.
2. Let \(s(z)=(1+iz)/(1-iz)\). A norm-one square root of \(s(z)\) exists exactly when \(L^2=1+z^2\) in \(\mathbb Q\), in which case the roots are \(\pm(1+iz)/L\). The element \(s(z)\) is a fourth power in \(\mathbb T\) exactly when one can also solve \(B^2=(1+L^{-1})/2\) in \(\mathbb Q\). This uses the identity that a norm-one \(e+if\) is a square exactly when \((1+e)/2\) is a rational square. At \(e=-1\) its square roots are \(\pm i\).
3. For the original phases \(x=(a/\bar a)^2,\ y=(c/\bar c)^2\) it is necessary and sufficient on the norm-one torus that \(w\in\mathbb T^4\) and \(u\in\mathbb T^2\). Indeed take a square root \(x\in\mathbb T^2\) of \(w\) and put \(y=u/x\). The other sign for \(x\) still lies in \(\mathbb T^2\) since \(-1=i^2\). Apply the fourth-power test to \(m\) and the square test to \(n\). The intermediate lift with \(x,y\in\mathbb T\) alone only requires the square test at \(m\).
4. To impose the prime norms, take the indicated norm-one roots \(\tau_a^2=x,\tau_c^2=y\). A root \(\tau\ne-1\) has \(\tau=z/\bar z\) for the primitive Gaussian slope representative \(z=h+ik\) with \(k/h=\Im\tau/(1+\Re\tau)\). At \(\tau=-1\) take the imaginary axis. Test the resulting \(h^2+k^2\) for odd primality and distinctness. A choice of sign of \(\tau\) accounts for multiplication of \(z\) by a Gaussian unit. The full A layout still has the separate existence and alignment test for \(b\) of prime norm \(q\).

All steps of these lift tests are effective **for a given rational point of the quartic**.

## A surviving arithmetic restriction at seven

The prime \(7\) is inert in \(K\). The norm-one group in \(\mathbb F_{49}^\times\) has order eight. The reductions of \(a,c\) of odd prime norms are units at \(7\), so \(w^2=u^4=1\) there. The exact restrictions of the projected equation are
\[
P(1,u)=3(u-1)(u^2-u+1),\qquad
P(-1,u)=-(u-1)(3u^2+u+3).
\]
If \(u\ne1\) and \(u^4=1\), then \(u=-1\) or \(u^2=-1\). In the first case the two quadratic factors become \(3,5\), and in the second they become \(-u,u\). Hence \(u=1\) and \(w=\pm1\) modulo \(7\). This is an all-height constraint on an admissible lift.

At \((w,u)=(1,1)\) the Cayley coordinates \(m,n\) reduce to zero. The local equation has linear term \(2m+3n\) and higher terms of odd degree at least three. Thus \(n/m=-2/3+O(m^2)\), and reduction of \([1:n/m:mn]\) is the reduction of \([3:-2:0]\). At \((-1,1)\) use \(M=1/m\) and \(n\). The equation \(M^4Q(1/M,n)\) has linear term \(-6M-7n\) and higher terms of odd degree at least three. Hence \(M/n=-7/6+O(n^2)\). The invariant point is \([M/n:M^2:1]\), reducing to \([0:0:1]\), which is the reduction of \([7:0:-6]\). The local implicit function expansions hold integrally over \(\mathbb Z_7\) since \(3\) and \(6\) are units. Thus any admissible lift is confined to these two disks on the quartic.

These disks cannot be discarded by local nonexistence of phase lifts alone. In particular at the identity one may put \(a=1+i\alpha,c=1+i\gamma\). The corresponding true Cayley coordinates have linear terms \(4\alpha,2(\alpha+\gamma)\), respectively. The resulting equation normalized by \(2\) has linear term \(7\alpha+3\gamma\); for every prime at least one of these coefficients is a unit. The integrality after dividing by \(2\) follows since both Cayley coordinates are locally represented by rational functions with numerators divisible by \(2\) and denominators of constant term \(1\). Hensel's lemma gives nonzero phase lifts arbitrarily close to the identity over every \(\mathbb Q_\ell\). The local slopes and their sum can be taken nonzero by the implicit function theorem in characteristic zero. The global norm-primality conditions impose further arithmetic.

## Obstruction to smaller quotients

The exact calculation checks smooth reduction of the plane quartic modulo \(7\) in the three projective charts. Counting points over \(\mathbb F_7,\mathbb F_{49},\mathbb F_{343}\) gives \(10,78,319\), respectively. Newton identities and reciprocal symmetry give the Frobenius polynomial
\[
f(T)=T^6+2T^5+16T^4+21T^3+112T^2+98T+343.
\]
Modulo \(2\), this is \(T^6+T^3+1\), irreducible because its roots have order \(9\) and the order of \(2\bmod 9\) is \(6\). Thus \(f\) is irreducible over \(\mathbb Q\).

For absolute simplicity, compute \(\operatorname{Res}_T(f(T),f(zT))\) and remove \((z-1)^6\). The remaining primitive factors over \(\mathbb Q\) have degrees \(6,12\), multiplicities \(1,2\), and leading coefficients \(49,343\). They are irreducible by exact factorization. Neither can be cyclotomic since primitive integral cyclotomic polynomials are monic. Thus no ratio of distinct Frobenius roots is a root of unity. Every positive power of Frobenius still has six distinct conjugate roots and an irreducible characteristic polynomial. Its Jacobian is therefore simple over each finite extension of \(\mathbb F_7\), by factorization of Frobenius polynomials under isogeny. Specialization of endomorphisms at good reduction makes the characteristic-zero Jacobian absolutely simple.

A nonconstant map to a curve of genus one or two would pull its Jacobian into this Jacobian, contradicting absolute simplicity. A further involution with genus-zero quotient would make the smooth plane quartic hyperelliptic, which is impossible. Riemann–Hurwitz forces the quotient of any involution to have genus at most two, so this also rules out all geometric involutions of the quartic.

## Effective scope

The scan uses primitive integral projective coordinates. It explicitly applies the test \(Z/Y\in\mathbb Q^{\times2}\) off the three coordinate lines. The coordinate-line restrictions are
\[
F(0,Y,Z)=YZ(Z-Y)(5Z+9Y),\qquad F(X,0,Z)=-X^2Z(7Z+6X),
\qquad F(X,Y,0)=X^2Y(3Y+2X).
\]
Their seven rational points are excluded by the required Cayley chart. For maximum absolute coordinate at most \(100\), there are thirteen points up to simultaneous sign. The six off-axis points give \(Z/Y\) in \(\{-1,3,-45/29,3/5,49/31\}\), all nonsquares. Thus this entire height range gives zero lifts. A global height cap is unavailable. [Exact calculation](../evidence/EFECoordinateQuotient.py) · [Calculation log](../evidence/logs/EFECoordinateQuotient.py.log)

### Scope of the classical Chabauty argument

Let \(J\) be the quartic's Jacobian and work at its good prime \(7>2g\). If the rational rank is below three, there is a nonzero annihilating regular differential over \(\mathbb Q_7\). Scale it to have nonzero reduction. On a disk where the reduction vanishes to order \(e\), Coleman's local bound is at most \(1+e\) rational points. Here every \(e\le 2g-2=4<7-1\). This is the classical Chabauty–Coleman bound, applied to each annihilating form.

The following pairs are distinct rational points in single residue disks:
\[
\begin{array}{c|c}
\text{disk mod }7 & \text{known points}\\ \hline
[0:0:1]&[0:0:1],\ [7:0:-6]\\
[0:1:0]&[0:1:0],\ [21:-31:-49]\\
[0:1:1]&[0:1:1],\ [0:5:-9].
\end{array}
\]
Every nonzero reduced annihilating form must vanish on all three disks. Adjunction identifies the canonical forms on a smooth plane quartic with the restrictions of linear forms, so the reduction must be a scalar multiple of \(X\). This also gives \(\operatorname{rank}J(\mathbb Q)\ge2\): the lattice of integral annihilating forms is saturated in the lattice of regular differentials, and a rank of \(J(\mathbb Q)\) at most one would make its reduction at least two-dimensional.

On the first of the two allowed disks, centered at \([3:-2:0]\) modulo \(7\), \(X\) is nonzero. Its unique possible rational point is the known \([3:-2:0]\). On the second disk, centered at \([0:0:1]\), the line \(X=0\) cuts the quartic with multiplicity one, by \(F(0,Y,Z)=YZ(Z-Y)(5Z+9Y)\). The disk has at most two rational points and both are already known. All three of these rational points are on the coordinate boundary and cannot lift. Thus **rank two suffices to rule out the entire \(A(+,+,+)\) orientation**. The Coleman argument uses only these disks, not a complete list of rational points.

The three displayed differences do not by themselves prove rank three. Denote the listed pairs by \((P,Q),(R,S),(T,U)\), in order. The line \(6X-7Y+7Z=0\) has section \(Q+S+2T\), as seen from \(F(7h,k,k-6h)=32h^2k(31h+3k)\). The section of \(X=0\) is \(P+R+T+U\). Comparing the two line divisors gives \([Q-P]+[S-R]=[U-T]\) in \(J(\mathbb Q)\). The independent bitangent classes in [EFECoordinateRank](EFECoordinateRank.md) prove that the rank-two hypothesis of the argument fails.

## Verification scope

[EFECoordinateQuotient.lean](../lean/MagicSquareResearch/EFECoordinateQuotient.lean) checks the cleared Cayley identity, projective quartic and coordinate-line identities, fixed-point evaluations, rational chart lift, square and fourth-power tests, the power-class filter at \(7\), explicit nonsquare values, and the point and line identities for the Chabauty reduction. The finite-field smoothness and point counts, Frobenius factorization, and bounded enumeration are exact computations. Descent, genus, the local disk argument and the simplicity deduction are written. The local point bound uses Coleman’s theorem as an external input. [Lean audit](../evidence/logs/EFECoordinateQuotient.log)

