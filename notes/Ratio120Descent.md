# Explicit descent at the offset 120/169

The lift conditions in [WitnessOffsetRatioFixed.lean](../lean/MagicSquareResearch/WitnessOffsetRatioFixed.lean) produce a point on
\(E: y^2=x(x-A)(x-B)\) with \(A=14400\), \(B=28561\), and \(0<x<A\). Its abscissa is a rational square. The proof in [Ratio120Descent.lean](../lean/MagicSquareResearch/Ratio120Descent.lean) shows that every rational point of \(E\) with square abscissa has zero ordinate. This already excludes the lift.

## Square classes and representatives

[Ratio120DescentClasses.lean](../lean/MagicSquareResearch/Ratio120DescentClasses.lean) applies the integral quartic extraction to \(E\) and its companion \(w^2=z(z+2401)(z+83521)\). The positive base classes are \(1,2\), and the signed companion classes are \(1,-1\). The module reuses the established exclusions and certifies the remaining signed representatives modulo the same small prime powers.

For \(x=p^2\) and \(y\ne0\), the inverse isogeny gives \(z=(4x-85922+4y/p)/2\) and
\[
  x-A=\frac{(z+14161)^2}{4z},\qquad
  x-B=\frac{(z-14161)^2}{4z}.
\]
Thus both differences are squares or both are negatives of squares. In the second case \(x\mapsto AB/x\) turns them into squares and preserves the doubled abscissa. A split representative has \(x>B\) and square values \(x,x-A,x-B\).

## Halving and dyadic descent

For positive roots \(p,q,r\) of those three square values, the abscissa \(h=(p+q)(p+r)\) has ordinate \(h(q+r)\) and doubles to \(x\). If its class is 2, use the chord through the order-four point at abscissa \(48672=2\cdot156^2\). The chord product identity makes the translated abscissa square. Writing \(D(x)\) for the doubled abscissa, the two halves before and after the chord construction satisfy
\[
    (D(h)-B)(D(h')-B)=20111^2.
\]
[Ratio120DescentTranslate.lean](../lean/MagicSquareResearch/Ratio120DescentTranslate.lean) proves this directly from the chord identities.

Define the measure of a split abscissa to be \(\lvert v_2(x-B)\rvert\). The reciprocal relation preserves this measure on the doubled abscissae, since \(20111\) is odd. On a split abscissa itself, the doubling formula gives
\[
  v_2(D(x))=-2-\lvert v_2(x-B)\rvert,\qquad
  v_2(D(x)-B)=v_2(D(x)).
\]
[Ratio120DescentDyadic.lean](../lean/MagicSquareResearch/Ratio120DescentDyadic.lean) checks both valuation cases. Consequently the halving, translation when required, and passage to a split representative give a strictly smaller measure. A least split measure cannot exist.

The final theorem is `MagicSquares.Witness.OffsetRatio.no_fixed_lift`. It uses the interval only to make the ordinate nonzero. The square-abscissa obstruction itself uses no height bound.
