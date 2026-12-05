# Dyadic span of rational Mumford evaluations

Let \(u,v\in\mathbb Q[X]\), with \(u\) monic of degree at most two and \(u\mid X D(X)-v^2\). For every global representative
\[
(-1)^{e_0}\theta^{e_1}\eta^{e_2}(\pi_1\pi_2)^{e_3}
  =(-1)^{\deg u}u(\theta) q^2,\qquad q\ne0,
\]
the last bit \(e_3\) vanishes. This applies to every such representative, including the constant and linear charts. [Lean theorem](../lean/MagicSquareResearch/MixedDyadicMumfordSpan.lean)

In each exact quadratic factor choose \(t=(\theta-1)/2\). In the integral bases from the dyadic squareclass comparison, \(t\) reduces to the scalar 0 in the factor \(F\) and to 1 in \(G\) modulo 2. Divide \(u(1+2T)\) by a coefficient of largest dyadic absolute value, obtaining \(P=a+bT+cT^2\) over \(\mathbb Z_2\) with a unit coefficient. This also handles coefficients with arbitrarily large dyadic denominators. A scalar multiplier contributes a square to each quadratic norm. [Disk coordinates and normalization](../lean/MagicSquareResearch/MixedDyadicMumfordSpanDisks.lean)

If the reduction of \(P\) is nonzero at either digit, its value there has unit norm. This always occurs in degree at most one. Otherwise its reduction is \(T(T+1)\). Hensel lifts the root 1, and the other root is integral and reduces to 0. For either lifted root \(r\), put \(x=1+2r\). Divisibility gives the actual dyadic ordinate \(y=v(x)\). The two norm identities are
\[
4N_F(t_F-r)=F(x),\qquad 4N_G(t_G-r)=G(x).
\]
The norm in the opposite disk is a unit. Since \(x\) is a unit and \(y^2=xF(x)G(x)\), the other norm also has even valuation. Applying this argument to each root individually and multiplying gives even norm valuation for the quadratic evaluation. The point at \(x=0\) is included in the linear case, where both quartic evaluations use \(-\theta\). [Parity at split points](../lean/MagicSquareResearch/MixedDyadicMumfordSpanPoints.lean)

Every named representative with \(e_3=1\) has norm valuation exactly one in both factors, by the certified residues of its integral coordinates. Multiplication by the nonzero square \(q^2\) preserves norm parity. Thus the even valuation in at least one factor excludes \(e_3=1\). The verified squareclass comparison supplies a single local mask for both factors for every remaining global mask. [Local membership](../lean/MagicSquareResearch/MixedDyadicMumfordSpanRows.lean) · [Norm obstruction](../lean/MagicSquareResearch/MixedDyadicMumfordSpanNorm.lean) · [Squareclass comparison](../lean/MagicSquareResearch/MixedDyadicSquareclass.lean)
