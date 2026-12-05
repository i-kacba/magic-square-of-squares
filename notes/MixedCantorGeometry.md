# Cantor addition in the affine ideal class group

Let \(g=X(X^4-16X^3+126X^2+80X+1)\) and let \(R\) be the affine
coordinate ring of \(Y^2=g(X)\). [MixedCantorGeometryRing.lean](../lean/MagicSquareResearch/MixedCantorGeometryRing.lean)
constructs \(R\) as the quadratic algebra over \(\mathbb Q[X]\).
A norm argument with degrees \(2\deg a\) and \(5+2\deg b\) proves
that \(R\) is a domain. A rational Bézout identity for \(g,g'\)
supplies the squarefreeness used by the ideal arguments.
[MixedCantorGeometryCoordinate.lean](../lean/MagicSquareResearch/MixedCantorGeometryCoordinate.lean)
identifies this ring with \(\mathbb Q[X,Y]/(Y^2-g)\) and verifies the
Mumford generators and the involution \(Y\mapsto-Y\).

For a valid chart put \(I(u,v)=(u,Y-v)\).
[MixedCantorGeometryIdeals.lean](../lean/MagicSquareResearch/MixedCantorGeometryIdeals.lean) proves
\[
  I(u,v)I(u,-v)=(u).
\]
Indeed, if \(g-v^2=uq\), the colon of this product by \(u\) contains
\(u,q,Y-v,Y+v\). It therefore contains \(v\), and differentiating
\(g=v^2+uq\) shows that it contains \(g'\) as well as \(g\).
Bézout makes this colon the unit ideal.

For interpolation let \(g-W^2=cuvz\), with \(c\in\mathbb Q^\times\),
and write \(t=Y-W\). Then
\[
  (u,t)(v,t)(z,t)=(t).
\]
The product sits inside \((t)\) because \(cuvz=t(Y+W)\).
Its colon by \(t\) contains \(uv,uz,vz,t^2,Y+W\). The radical of the
colon contains \(W\) and the three pairwise products. The polynomial
identity and its derivative put both \(g\) and \(g'\) in the radical.
Bézout gives the reverse containment. This handles repeated
abscissa factors in the tangent step.

[MixedCantorGeometry.lean](../lean/MagicSquareResearch/MixedCantorGeometry.lean) passes
these identities to Mathlib's class group of invertible fractional
ideals. `affine_cantor` instantiates `MixedCantorLog.CantorInterpretation`
using the actual Mumford ideals. `eleven_class` proves
\[
  [I_{11P}]=11[I_P]
\]
in this class group, with no geometric assumptions. The hypothesis of
the same type in `normalized_log_forty` can be instantiated with
`affine_cantor`, taking `classOf` as the class map.

To use these classes in the logarithm, the divisor-of-ideal
convention sends an integral Mumford ideal to its effective divisor,
followed by subtraction of its degree times the rational point at
infinity. This is the degree-zero identification with the
projective Jacobian. The logarithm and reduction compatibility for
that identification belong to the separate Chabauty argument.

