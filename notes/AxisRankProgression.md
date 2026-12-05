# Group progressions on the physical axes

The MagicNumbers theorem applies to a nonzero rational parameter \(b\) and three finite rational doubles on \(E_b:y^2=x^3-b^2x\). The three abscissae are pairwise distinct and form an arithmetic progression in some order. The theorem excludes \(A+C=2P\) whether \(x(P)\), \(x(A)\), or \(x(C)\) is the arithmetic midpoint. Negating either endpoint preserves its abscissa, finiteness, and membership in the doubles. [MagicNumbers, *All orderings of an elliptic group progression*](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fvaluation-complement-20260909%2FGROUP_PROGRESSION.md)

Put \(Q=C-P\) under the proposed relation. Both \(P\) and \(Q\) are finite doubles, and \(P-Q=A,\ P+Q=C\). Write \(u=x(P),v=x(Q),k=b/u,z=v/u\). Finiteness of the endpoints gives \(u\ne v\). The split square tests give a nonzero rational square \(z\) and rational squares \(1\pm k\). For reduced \(k=N/D\), clearing the square denominator gives integral squares \(D(D\pm N)\) and \(D^2-N^2\). Their residues modulo three and coprimality give \(3\mid N\) and \(3\nmid D\).

The chord formulas give \(S=x(P+Q)+x(P-Q)\) and \(D_x=x(P+Q)-x(P-Q)\) with

\[
(u-v)^2 S=2(u+v)(uv-b^2),\qquad (u-v)^2D_x=-4y(P)y(Q).
\]

If \(S=2u\), the residual is \(z(3-k^2)=1+k^2\), forcing \(v_3(z)=-1\). If the arithmetic midpoint is either group endpoint, \(S-2u=\pm3D_x\). Both signs give

\[
[z(3-k^2)-(1+k^2)]^2=36z(1-k^2)(z^2-k^2).
\]

For \(v_3(z)\ge0\), the left side is a unit and the right side is divisible by nine. For \(h=v_3(z)<0\), evenness gives \(h\le-2\). The two valuations are \(2h+2\) and \(3h+2\), which are distinct. A zero right side is also impossible. [Local Lean proof](../lean/MagicSquareResearch/AxisRankProgressionLocal.lean)

`MagicSquareAxisRankProgression.no_group_progression` verifies the obstruction in Mathlib's affine group. `double_of_positive_split` constructs a rational half for either ordinate of every physical point from the three positive squares on its line. `both_axes_of_lines` then excludes \(2P_i=\pm P_j\pm P_k\) for distinct indices and independent signs on either axis of the supplied board in its original scale. `official_has_no_signed_double` uses the exact upstream existence proposition. [Lean proof](../lean/MagicSquareResearch/AxisRankProgression.lean) · [Axiom audit](../evidence/logs/AxisRankProgression.log)
