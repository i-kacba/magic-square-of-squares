# Norm of the actual Edge01 evaluation

For the exact affine `DivisorClass` of the 24/25 edge, write the three
components of `etaleEvaluation G` as \((\alpha,\beta,\gamma)\) in the
square classes of \(\mathbb Q,\mathbb Q(\sqrt{105}),\mathbb Q(\sqrt{385})\).
The theorem `etaleEvaluation_norm` gives
\[
\alpha\,N_{\mathbb Q(\sqrt{105})/\mathbb Q}(\beta)\,
N_{\mathbb Q(\sqrt{385})/\mathbb Q}(\gamma)=1 .
\]
Here `squareClassNorm` is induced by the actual field norm on units.
The theorem applies to all classes and uses their actual Mumford charts.

In monic coordinates write \(F=Z(Z^2-A)(Z^2-B)\), with
\(A=462^2\cdot105\) and \(B=240^2\cdot385\). For a nonbranch monic
irreducible factor \(p\) of a chart abscissa, the product of the three
signed evaluations and norms is
\((-1)^{\deg p}\operatorname{Res}(F,p)=\operatorname{Res}(p,F)\).
Over the residue field \(\mathbb Q[z]/(p(z))\), the chart equation gives
\(F(z)=v(z)^2\), so this resultant is the square of \(N(v(z))\).

For a branch factor \(p\) and \(F=pq\), the leading Taylor coefficient
at its branch root is \(p'(\theta)\). The regularization replaces
the zero factor with \(-p'(\theta)/F'(\theta)=-1/q(\theta)\) before the
signed leading-coefficient adjustment. The three possible branch factors
each give total norm exactly one. Multiplying over the irreducible
factors preserves the result, including multiplicities. The scalar
leading coefficient introduced by \(Z=4620X\) contributes one.

The theorem `pair_norm` computes the factor norm of \(c+d\sqrt D\)
as \(c^2-Dd^2\). For any rational pairs representing the actual
components, `norm_rows` proves the positive sign and the even valuation
required by the seven norm equations of FullTwo. The parity theorem
holds at every rational prime. The comparison with the finite matrix
still needs the identification with products of the 26 named generators
and the agreement of the finite column encodings with those generators.

