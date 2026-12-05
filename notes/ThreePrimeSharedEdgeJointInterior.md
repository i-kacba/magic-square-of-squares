# Three interior indices at one exceptional edge

Let the center root be \(p^2q^2r\). At the excluded edge \(s\) take the indices 1 or 3 for each of \(p,q\) and the index 1 for \(r\). The three retained columns, in corner, corner, edge order, have extreme indices in all three rows. Conjugate each retained word as needed so that its simple-prime factor is \(R^2\). Write \(B_i\) for the corresponding squared depth-two block. Its factors are sides of \(P^8,Q^8\). The shared squared word has the form \((pq)^2r^2X\), where \(X\) is the corresponding product of sides of \(P^4,Q^4\).

## The same signs at all three moduli

Use \(d=(x,y,x+y,x-y)\). Let \(\kappa=-1\) if \(s\) is the sum edge and \(\kappa=1\) if it is the difference edge. Choose integer signs \(e_0,e_1,e_2\) so that multiplying the three Gaussian projections by these signs gives \(x,\kappa y,x+\kappa y\). With these same signs, define
\[
  L=e_0B_0+e_1B_1-e_2B_2,\qquad
  M=e_0B_0-e_1B_1.
\]
The two exact equations are
\[
  \operatorname{Im}(LR^4)=0,\qquad
  \operatorname{Im}(MR^4)=d_s,\qquad
  |d_s|=(pq)^2r^2|\operatorname{Im}X|.
\]
Modulo each of \(p^2,q^2,r^2\), the common removed direction vanishes. The signed retained projections have coefficients \(1,1,2\) against \(x\). [Signed equations](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointExact.lean)

A pair with a common \(P\) side and opposite \(Q\) sides therefore gives one comparison on \(Q^8,\overline{Q^8}\), with the same sign product at \(p^2\) and \(r^2\). The analogous pair interchanges \(P,Q\) and uses \(q^2,r^2\). Both comparisons at \(r^2\) use the same component. At a depth-two modulus the killed factor is the inactive \(P\) or \(Q\) side. At \(r^2\) it is the inactive \(R\) side, and the common depth-two block has unit image. In each comparison the canceled product is a unit.

If \(i,j\) are the ordered pair with \(Q,\bar Q\), \(c_i,c_j\) are their coefficients, and \(\delta=e_ie_j\), then \((pr)^2\) divides
\[
  N(c_jQ^8-\delta c_i\overline{Q^8}).
\]
For equal coefficients it divides one particular coordinate of \(Q^8\), giving \(pr\le q^2\). For coefficients 1 and 2, the skew norm gap gives \(6(pr)^2<q^8\). The other pair gives the exchanged restrictions. With two doubled pairs they imply \(36r^4<(pq)^6\). In the mixed case the corresponding pure bound \(pr\le q^2\) or \(qr\le p^2\) must hold. At least one pair has unequal coefficients, so \(r\) satisfies the existing skew-prime conditions. [Simultaneous projections](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointProjections.lean) · [Skew norm gap](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointGap.lean)

## Exclusion and finite reduction

Suppose the two retained corners are the conjugate pair \(X^2,\overline{X^2}\), in either order. Equal corrected signs would give
\[
  (pq)^2r^2|\operatorname{Im}X|
    = |4\,\operatorname{Re}X\,\operatorname{Im}X\,\operatorname{Re}(R^4)|.
\]
Distinctness gives \(\operatorname{Im}X\ne0\). Cancellation would make an odd integer a multiple of four. This excludes the equal-sign setting with that assignment of the shared word.

For every remaining setting, put \(g_L=\gcd(|\operatorname{Re}L|,|\operatorname{Im}L|)\). The real part of \(L\) is odd. Primitivity of \(R^4\) and the first exact equation give \(L=k\overline{R^4}\), with \(k\ne0\) and \(|k|=g_L\). The two tests are
\[
  N(L)=g_L^2r^4,\qquad
  \operatorname{Im}(M\bar L)^2=(pq)^4N(L)\operatorname{Im}(X)^2.
\]
The first fixes \(r\) once the sides and signs are fixed. The second depends only on \(P,Q\) and the chosen sides and signs, and supplies a further filter when the candidate from the first test is prime. For fixed \(P,Q\) there are 24 injective triples of the four side pairs, and eight sign triples. Each of the resulting 192 entries determines at most one \(r\) before the second equation, parity exclusion, and paired comparisons. These conditions apply to the original board with its eight lines and actual Gaussian words. [Finite reduction on the original board](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointInterior.lean)

The skew signs control uses \(1+2069i\). One skew norm is divisible by \(5^2\), the other by \(13^2\), and neither by \((5\cdot13)^2\). The second control uses a synthetic retained triple with \(L=-7-24i=\overline{(2+i)^4}\). It passes primitive fourth-power recovery at \(r=5\) and fails the squared test from the exceptional edge. [Lean controls](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointControls.lean)

