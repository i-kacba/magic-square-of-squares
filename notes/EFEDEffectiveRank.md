# Rank obstruction and conditional exclusion for D(-,+,+)

Let \(C\) be the smooth projective \((3,3)\) quotient over \(\mathbb Q\) with
coordinates \(k,l\) and equation
\[
 F=k(1-9k)l^3+(3k^3-4k^2+4k+1)l^2+
 (3k^3+20k^2-4k-3)l+3k^2+k=0.
\]
Let \(J\) be its Jacobian. **The rational rank of \(J\) is at least two. If it
is two, the physical \(D(-,+,+)\) orientation is excluded for all distinct
odd prime norms.** The genus, the quotient of the actual stripped
determinant and the arithmetic lift are established in
[EFEDEffective](EFEDEffective.md).

## Two independent logarithms at 5

The model has good reduction at 5. The discriminant of the binary cubic in
\(l\) is \((3k-1)^2 H(k)\), of affine and homogeneous degree 12 at 5.
The degree-ten \(H\) stays squarefree and coprime to \(3k-1\) there. A
simple discriminant zero gives a smooth ramification point. At the triple
root \((1/3,1)\), the fiber is \(-2(l-1)^3/3\) and \(F_k=32/3\) is a unit.
These tests also cover the projective boundary, since the discriminant
does not vanish over \(k=\infty\).

Use the adjunction basis of differentials with numerator sections
\[
 (1,l,k,kl)\quad\text{over the common factor }dk/F_l .
\]
It is an integral basis at 5. Adjunction identifies the canonical sheaf
with the restriction of \(\mathcal O(1,1)\); the four displayed sections
restrict to a basis on the special and generic fibers.

The two rational divisor classes are:

- \(D_1=[(0,3)-(5/3,-9/7)]\). The two points reduce to \((0,3)\).
- \(D_2=[\sum_{P\in\mathcal P}P-\operatorname{div}_C(1+3l+3kl)]\), where
  the expression after \(\operatorname{div}_C\) denotes the zero divisor
  of the indicated section of \(\mathcal O(1,1)\). Here
  \[
  \mathcal P=\{(\infty,0),(0,3),(1,-1),(-1/3,1/3),(1/3,1),(1/9,\infty)\}.
  \]
  The six reductions are distinct and transverse zeros of that section on
  \(C_{\mathbb F_5}\). Their degree is the full intersection number
  \((1,1)\cdot(3,3)=6\). The six points of the exact canonical section
  each lift a respective reduction over \(\mathbb Q_5\), and their sum is
  the indicated rational divisor.

The logarithms of both classes are tiny integrals, summed over the pairs of
points in the same disks. To compute them modulo 25, use affine charts with
each infinite coordinate inverted. In a chart with \(r\) inversions,
\(F_{\rm ch}\) is obtained by reversing the corresponding degree-three
coefficients. The differential carries the sign \((-1)^r\), and the
numerator exponents in the inverted coordinates are reversed in degree one.
With a partial derivative of \(F_{\rm ch}\) that is a unit, the first-order
tiny integral is the increment in the other coordinate multiplied by the
value of the differential on the residue disk. Terms of order \(n\ge2\) in
the integrated power series have valuation at least
\(n-v_5(n)\ge2\). Each canonical point is lifted modulo 25 by one Hensel
step for the two equations \(F_{\rm ch}=0\) and \(1+3l+3kl=0\) in that
chart. The determinant of the two gradients is nonzero at each step.

In the stated basis the normalized rows \(\log(D_i)/5\bmod5\) are
\[
 (1,3,0,0),\qquad (4,4,0,3).
\]
Their first two coordinates have minor \(2\) in \(\mathbb F_5\).
They are therefore independent over \(\mathbb Q_5\), which
proves \(\operatorname{rank}J(\mathbb Q)\ge2\).
[Exact calculation with the six local contributions](../evidence/logs/EFEDEffectiveRank.log)

## The two physical disks at 5

Use the stripped-frame signs \(s=-1,t=v=1\). The physical signs in the
exceptional component equations are \((\delta,\epsilon,\eta)=(1,1,-1)\).
Both exceptional components impose \(X^4=2\eta=-2\), with \(X\) a unit,
so neither \(p\) nor \(r\) equals 5. If \(q=5\), alignment with \(b^4\) gives
\(\bar b^4 T=b^4\bar T\). In the split component killing \(b\) the left
factor \(\bar b^4\) is a unit, so \(T=0\) there. The ratios from \(a,c\)
are units in the same component. With \(x=(a/\bar a)^2,\ y=(c/\bar c)^2\) and \(w=x^2,\
u=xy\), this means \(w=1\), \(u^2=1\) in \(\mathbb F_5\). But the cleared
second error is \(1+w^2-wu^2=1\) in that component. Thus \(q\ne5\).
[Exceptional component equations](EFEExceptional.md) · [Full-frame lift](EFEDEffective.md)

All three generators therefore have unit norm at 5. In both split
components, \(x,y\) are squares in \(\mathbb F_5^\times\), so the projected
phases satisfy \((w,u)=(1,\pm1)\). Let \(m,n\) be their Cayley coordinates,
and \(k=n/m,\ l=mn\). At \((1,1)\), the local equation has linear term
\(m+3n\). Both coordinates are in \(5\mathbb Z_5\) and nonzero for the
physical lift. They have the same valuation, since the two linear
coefficients are units. Dividing by \(m\) gives the reduction
\((k,l)=(-1/3,0)\). At \((1,-1)\), write \(N=1/n\). The linear term
\(3m+3N\) yields \((k,l)=(\infty,-1)\) by the same reasoning.
The centers of the two possible disks modulo 5 are thus \((3,0)\) and
\((\infty,4)\), and each has a known rational boundary point,
respectively \((-1/3,0)\) and \((\infty,-1)\).

## Exclusion at rank two

Under a rank upper bound of two, the \(5\)-adic annihilator of
\(J(\mathbb Q)\) has dimension two. Its intersection with the integral
differential lattice is saturated, so its reduction also has dimension
two. The reduction is contained in the orthogonal complement of the two
normalized logarithms and hence equals it. In particular there is an
annihilating differential whose reduced numerator is the third basis section,
\(k\) in the affine chart.

The two physical disks have basis evaluation vectors \((1,0,3,0)\) and
\((0,0,1,4)\) in their respective charts. The chosen differential is
nonzero on both reductions. The tiny integral of a differential with
nonzero reduction between distinct rational points in a single disk
cannot vanish: its linear term has valuation \(v_5(h)\) for a nonzero
parameter difference \(h\in5\mathbb Z_5\); all terms of order \(n\ge2\)
have strictly larger valuation \(nv_5(h)-v_5(n)\). Therefore any rational
point in either disk equals the corresponding known boundary point.
The physical quotient has nonzero finite \(k,l\), so neither boundary point
lifts.

The lower rank bound and the restriction to two disks are unconditional.
The upper bound \(\operatorname{rank}J(\mathbb Q)\le2\) remains open in
this calculation. No height scan or descent is used.
