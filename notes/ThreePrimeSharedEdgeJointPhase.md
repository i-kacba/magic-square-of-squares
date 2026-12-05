# Phase curves at the shared edge with three interior indices

Take center root \(p^2q^2r\). The shared edge has the indices 1 or 3 for both depth-two primes and 1 for the simple prime. Orient the three retained words at \(R^2\). Write \(z=P^4/p^2\) and \(w=Q^4/q^2\) for the rational phases of norm one, choosing the indicated sides of the generators after the changes below. The pivot of the retained three side pairs is the vertex adjacent to both others. Orient the generators according to the pivot and put
\[
  U=zw,\qquad V=\bar z w,\qquad U^2=a+ib,\quad V^2=c+id.
\]
The three retained phases are \(U^2,V^2,\overline{V^2}\). The shared half phase is \(U,\bar U,V\), or \(\bar V\). It enters the test through \(Y^2\), for \(Y=\operatorname{Im}U\) or \(\operatorname{Im}V\) with \(Y\ne0\).

## The 192 assignments give seven orbits

Complementing one side row replaces that prime generator by its conjugate. Exchanging the two prime rows interchanges their names. Both changes preserve the Gaussian words. The two retained corners may be exchanged by a reflection. For corrected signs, \((x,y)\mapsto(\lambda x,\mu y)\) induces \(\kappa\mapsto\lambda\mu\kappa\), where \(d_s=x-\kappa y\). All three corrected signs are multiplied by \(\lambda\). Exchanging \(x,y\) interchanges the first two corrected signs and multiplies the three by \(\kappa\). Thus the sign moves are common negation and corner exchange. There is no independent change of one corrected sign.

The third sign is normalized to \(+\). With a corner pivot put it in column 0 and order the two prime rows so that the retained phases are \([U^2,V^2,\overline{V^2}]\). With an edge pivot the order is \([V^2,\overline{V^2},U^2]\).

| Orbit | Pivot | Corrected signs | Number of assignments |
| --- | --- | --- | ---: |
| 0 | corner | \(+++\) | 32 |
| 1 | corner | \(+-+\) | 32 |
| 2 | corner | \(-++\) | 32 |
| 3 | corner | \(--+\) | 32 |
| 4 | edge | \(+++\) | 16 |
| 5 | edge | \(+-+\) | 32 |
| 6 | edge | \(--+\) | 16 |

Lean proves completeness and disjointness of these orbits, and checks their sizes. The rescaled determinant test is invariant under the listed moves with the corresponding rephasing. [Orbits](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhaseOrbits.lean) · [Move invariance](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhaseForms.lean)

## Factored forms

Write \(F=\operatorname{Im}(M\bar L)^2-N(L)Y^2\) after normalization. The original integer expression is \((pq)^{16}F\), since each \(B_i,L,M\) is divided by \((pq)^4\) and \(X\) is divided by \((pq)^2\).

For corner orbits 0 through 3 with signs \((s,t,+)\),
\[
 \begin{split}
 D&=s(2t-1)bc-s(2t+1)ad+2tcd,\\
 F&=D^2-\bigl((sa+(t-1)c)^2+(sb+(t+1)d)^2\bigr)Y^2.
 \end{split}
\]
For equal-sign edge orbits 4 and 6 with signs \((s,s,+)\), and for opposite-sign edge orbit 5, respectively,
\[
 \begin{split}
 F_{\rm equal}&=(4d^2-Y^2)(2sc-a)^2-Y^2b^2,\\
 F_{\rm opposite}&=(4c^2-Y^2)(2d-b)^2-Y^2a^2.
 \end{split}
\]
In the equal-sign matched case \(Y=\operatorname{Im}V\), the first form has the factor \(Y^2\) with quotient
\[
 (16\operatorname{Re}(V)^2-1)(2sc-a)^2-b^2.
\]
Both matched equal-sign sectors are excluded by the parity of the exact shared-edge equation. [Formulas](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhaseForms.lean) · [Integer parity argument](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointExact.lean)

For reproducibility the separate symbolic replay factors all fourteen expressions over the Laurent variables \(z,w\) with rational coefficients. After removal of the common Laurent unit it finds the factors \((z-w)^2(z+w)^2\) in the two matched equal-sign cases, with one remaining factor of bidegree \((12,12)\). The other twelve numerators each have one factor of bidegree \((16,16)\). The replay multiplies the factors back exactly. The rational polynomial identities used to reduce the physical board are proved in Lean. [Replay source](../evidence/ThreePrimeSharedEdgeJointPhaseFactor.py) · [Replay output](../evidence/logs/ThreePrimeSharedEdgeJointPhaseFactor.log)

## Curves and sign restrictions for the conjugate corners

In orbits 4 and 6 the shared word must be mismatched, so \(Y=\operatorname{Im}U\). Put \(T=sc\). Using \(a^2+b^2=c^2+d^2=1\) and \(Y^2=(1-a)/2\), the equation is
\[
 (2T-a)^2(7+a-8T^2)=(1+a)(1-a)^2.
\]
It is quadratic in \(a\). Its discriminant is
\[
 (2T-1)^2(-64T^3-28T^2+60T+33).
\]
The value \(T=1/2\) would force \(a=1\) and \(Y=0\). Thus there is a rational point on
\[
 h^2=-64T^3-28T^2+60T+33,\qquad T=c\ (4),\quad T=-c\ (6).
\]

In orbit 5 the matched choice is \(Y=\operatorname{Im}V=v\). Write \(K=8c^2+c-1\). The equation is quadratic in \(b\),
\[
  (2d-b)^2K=(1-c)(1-b^2).
\]
Its discriminant is \(16(1-c)(8c^4+c^3-7c^2-c+1)\). Because \(1-c=2v^2\) and \(v\ne0\), the physical point gives
\[
 h=\frac{4c^2b-dK}{v},\qquad h^2=2(8c^4+c^3-7c^2-c+1).
\]
In the mismatched choice the exact surface coordinates instead satisfy
\[
 (2d-b)^2(7+a-8d^2)=(1-a)a^2.
\]
In both choices of orbit 5, the two signed comparisons at \(r^2\) use the same component. Their ratio equates the eighth powers of two units with opposite signs. The eighth power of their quotient is \(-1\), so reduction modulo \(r\) has order 16 and \(r\equiv1\bmod16\).

The theorem `square_phase` gives these conditions on the original integer square. It retains the two phases of norm one, their shared choice and the nonzero projection. This leaves rational point questions on the displayed curves with the constraint that \(U\) and \(V\) arise from the same \(z,w\). [Board reduction](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhase.lean) · [Sign congruence](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhaseSigns.lean)

The orbit-size control checks all seven sizes. The other control uses exact unit phases to distinguish both the shared-word choice and the corrected sign choice in the squared test. [Lean controls](../lean/MagicSquareResearch/ThreePrimeSharedEdgeJointPhaseControls.lean)

