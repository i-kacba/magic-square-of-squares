# Real local image of the Edge01 evaluation

For the exact monic model let
\[
A=462^2\cdot105,\qquad B=240^2\cdot385,\qquad
F(Z)=Z(Z^2-A)(Z^2-B).
\]
The five branch roots in curve order are
\((-\sqrt A,-\sqrt B,0,\sqrt B,\sqrt A)\).
For every exact affine divisor class, `etaleEvaluation_real` proves that
the first sign is positive, the second equals the third, and the fourth
equals the fifth. The statement applies to any choice of nonzero
representative of each component.

For a real linear Mumford factor the abscissa \(x\) satisfies \(F(x)\ge0\).
Its signed evaluation at \(\theta\) is \(x-\theta\) off the branch
and \(1/F'(\theta)\) when \(x=\theta\). The derivative signs in root
order are \((+,-,+,-,+)\). The corresponding positivity conditions are
\[
x\ge-\sqrt A,\quad x>-\sqrt B,\quad x\ge0,\quad
x>\sqrt B,\quad x\ge\sqrt A.
\]
The intervals on which \(F<0\) make these exactly the three stated
relations. A monic irreducible real factor with no real roots has
positive signed evaluation at every real abscissa. Multiplication over
the factors proves the result on charts of arbitrary degree. The
evaluation commutes with each real embedding, including the regularized
value, and changing the representative by a nonzero square preserves
its sign.

FullTwo packs the rational sign first and then the two signs at each
quadratic field. The positive embedding precedes the negative embedding
in each field, so the bit order is \((0,+\sqrt A,-\sqrt A,+\sqrt B,-\sqrt B)\).
With bit zero corresponding to the rational component, the sign
conditions are bit 2 equal to zero, bit 4 equal to bit 0, and bit 3
equal to bit 1. This gives the four codes \(0,10,17,27\).
`fullTwo_real_basis` verifies that the matrix uses the basis \([27,10]\).
`fullTwo_real_reduce` proves zero under the actual reducer at the real
place for any rational-pair representatives of the three components.
`fullTwo_real_exists` gives such representatives for every exact class.

The comparison uses the compiled FullTwo declarations directly.
Connecting the real rows to a global vector of 26 generator
coefficients also requires the global coordinate identification.

