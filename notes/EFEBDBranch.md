# B and D quartic discriminants

The bits `isD, s, t, v` select the D branch and the three negative
signs. In the formulas below \(s,t,v\) denote the corresponding numbers
in \(\{-1,1\}\).

With \(F=a+sb-tc\), \(G=a-sb-vd\), the determinant equation is
\(x^4y^2(\overline F G-F\overline G)=0\), where the bar inverts
both Laurent coordinates. The two rows of Laurent columns are
\((x^{-2}y^{-1},x^{-2}y,xy,x^2)\) and
\((x^{-2}y^{-1},x^2y^{-1},x^{-1},x^2y)\).
`equation_cleared` identifies this cleared equation with the quartic
given by the five explicit coefficient lists in `EFEBDBranchModel.lean`.
The cleared determinant fixes the overall sign convention. A change of
overall sign in the displayed quartic leaves its discriminant invariant.

For the quartic \(ay^4+by^3+cy^2+dy+e\), the certificate uses
\(I=12ae+c^2-3bd\), \(J=72ace+9bcd-27ad^2-27b^2e-2c^3\), and the
integral polynomial \(4I^3-J^2\). The theorem `equation_discr27`
identifies this polynomial over \(\mathbb Q[x]\) with exactly
27 times Mathlib's discriminant. The universal identity is checked from
Mathlib's modified Sylvester matrix for degree four.

- **B**. The degree-48 polynomial is squarefree over \(\mathbb Q\).
- **D**. The affine discriminant is \(x^2\) times a squarefree
  degree-44 polynomial with nonzero constant coefficient, up to the
  same scalar. The binary discriminant has degree 48. Its two boundary
  factors are \(X^2\) and \(Z^2\), and the remaining factor is the
  degree-44 homogenization of the affine tail.

The coefficient-list equality is proved in the kernel for each of the
16 sign choices. The candidates in `EFEBDBranchData.lean` are generated
by `EFEBDBranchGenerate.py`. The certificates preserve the degrees of
both the reduced discriminant and its derivative modulo 13. The checked
Bézout identity in that field makes the resultant nonzero over
\(\mathbb Q\), proving squarefreeness there. The coefficient arithmetic
is reflected from lists to Mathlib polynomials.

The clearing step can be inverted on the Laurent domain \(xy\ne0\).
