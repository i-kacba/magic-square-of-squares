# The Cantor and logarithm certificate at seven

The curve is \(Y^2=g(X)\), where
\(g(X)=X(X^4-16X^3+126X^2+80X+1)\). Take
\(P=[X^2-6X+1,22X-2]\) and \(T=[X,0]\).
The computation uses \(10P=11P-P\) for the displacement in the kernel
of reduction. Its fourth multiple is the required \(40P\).

[MixedCantorLogArithmetic.lean](../lean/MagicSquareResearch/MixedCantorLogArithmetic.lean)
checks seven exact polynomial steps over \(\mathbb Q\) for the trace
\(P+T,\ 2P,\ 2P+T,\ 3P,\ 4P+T,\ 7P+T,\ 11P\).
Every step checks the Bézout identity for the secant or tangent, the
interpolation congruences, the factorization of \(g-W^2\), and the value
of \(-W\) on the complementary factor. All output charts satisfy the
Mumford degree, monicity and divisibility conditions. The tangent also
checks that the common input is coprime to \(2v\). Geometrically, the
function \(Y-W\) has as its zero divisor the two input divisors
(counted with multiplicity) and the image of the output under
\((X,Y)\mapsto(X,-Y)\). The class identity follows by subtracting the
pole divisor at infinity.

[MixedCantorLogResidues.lean](../lean/MagicSquareResearch/MixedCantorLogResidues.lean) certifies that
the two endpoints have coefficients integral at seven, with reductions
\(P=[X^2+43X+1,22X+47]\) and \(11P=[X^2+36X+15,36X+12]\) modulo \(49\).
[MixedCantorLogPadic.lean](../lean/MagicSquareResearch/MixedCantorLogPadic.lean) lifts the coefficients
and the roots to actual points over \(\mathbb Z_7\) and checks their curve
equations and changes of parameters.

| Disk modulo 7 | \(P\) modulo 49 | \(11P\) modulo 49 | Parameter | Change divided by 7, modulo 7 |
|---|---|---|---|---|
| \((4,2)\) | \((32,16)\) | \((39,44)\) | \(X\) | \(1\) |
| \((2,0)\) | \((23,14)\) | \((23,7)\) | \(Y\) | \(-1\) |

At the first disk \(2Y\equiv4\) and at the second \(g'(X)\equiv1\).
At the second disk, differentiating the curve equation gives the
regular expression \(dY/g'(X)\) for \(dX/(2Y)\). The basis \((dX/(2Y), X\,dX/(2Y))\) therefore gives
\[
  (1/4)(1,4)-(1,2)\equiv(1,6)\pmod7.
\]
Multiplication by four gives \((4,3)\bmod7\).

[MixedCantorLog.lean](../lean/MagicSquareResearch/MixedCantorLog.lean) takes the following geometric
facts as theorem hypotheses for the actual Jacobian.

1. The rational Mumford charts represent divisor classes. The Cantor
   secant and tangent certificates give addition, and the branch class
   \(T\) has order dividing two.
2. The group reduction map sends both integral charts to the class of
   their common reduction \((4,2)+(2,0)-2\infty\).
3. The abelian logarithm divided by seven is an additive map on the reduction
   kernel to \(\mathbb Z_7^2\). Its reduction on the displacement \(11P-P\)
   equals the first-order integral of the two indicated differentials.
   In an integral local parameter with increment \(z\in7\mathbb Z_7\),
   the terms with index \(j\ge2\) have the factor \(z^j/j\), whose
   valuation is at least two. This explains the reduction to the
   constant coefficients of the regular differentials.

Under these laws, `normalized_log_forty` locates \(40P\) in the kernel and
proves its normalized logarithm has residue \((4,3)\).
`exists_unit_annihilator` supplies coefficients \(a,b\) which are both
units and for which \((a+bX)dX/(2Y)\) annihilates this logarithm.
[MixedCantorLogDisk.lean](../lean/MagicSquareResearch/MixedCantorLogDisk.lean) connects this direction
to [MixedGenusTwo.DiskUniqueness](../lean/MagicSquareResearch/MixedGenusTwo.lean). It uses the two
regular chart series and the proved nonvanishing of their primitives at
any nonzero small parameter. Its two additional geometric inputs are the
rank-one common-multiple property for the rational points of the
reduction kernel and the Abel–Jacobi identification of each local
primitive with the integral of the same regular differential.

