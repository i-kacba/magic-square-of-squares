# Good-prime support of the actual Edge01 evaluation

Let \(S=\{2,3,5,7,11,17\}\), the rational prime support used by
`EdgeOtherJacobiansFullTwo`. For a number field \(K\), write \(K(S,2)\)
for the classes in \(K^\times/K^{\times2}\) whose valuations are even
at all prime ideals outside \(S\).

**Kernel result.** For every class in the exact affine `DivisorClass`,
`Edge01SelmerImage.etaleEvaluation_good` puts its actual
`etaleEvaluation` in
\[
\mathbf Q(S,2)\;\times\;
\mathbf Q(\sqrt{105})(S,2)\;\times\;
\mathbf Q(\sqrt{385})(S,2).
\]
It applies to every representative of all three square classes.
`even_good_valuation` gives the corresponding integer parity statement.

The proof works with \(F(Z)=Z(Z^2-A)(Z^2-B)\), where
\(A=22411620\) and \(B=22176000\). At a good place every branch root
is integral and \(F'(\theta)\) is a unit. Near \(\theta\), the quotient
\(F(Z)/(Z-\theta)\) is a unit. Away from the branch residue and infinity,
\(Z-\theta\) is a unit. At infinity, \(F\) is monic of odd degree, so
\(W^2=F(Z)\) forces the valuation of \(Z\) to be even. In the case
\(Z=\theta\) the regularized factor is \(1/F'(\theta)\).

For an irreducible monic abscissa factor over any of the three coefficient
fields, a root after translation by \(\theta\) gives a closed point. The
norm of its translated abscissa is the signed polynomial evaluation.
Even valuations at every prime above the given good place therefore give
even valuation downstairs. Multiplication over the factors and cancellation
of the scalar leading coefficient give the result on any chart of the
actual group. The change of model uses the same
\(Z=4620X, W=4620^2 Y\) as the evaluation homomorphism.

The global arithmetic in `EdgeJ01SelmerAudit.md` classically identifies
these three groups with the 7, 9 and 10 generator coordinates used by
FullTwo. In the quadratic fields, the Minkowski bound
\(\sqrt{|d_K|}/2<10\) puts the required ideal class generators over
\(\{2,3,5,7\}\subset S\). Thus a fractional ideal whose exponents
outside \(S\) are even can be made supported on \(S\) by dividing its
generator by a square, and the audited S-unit generators give the
coordinates. The present kernel result supplies the evenness input.
The total norm of the actual evaluation is a rational square, which supplies the arithmetic content of the seven norm rows. Compatibility with the 26 generator coordinates, the bad-place image conditions and the pairing radical remain open. [Norm proof](../lean/MagicSquareResearch/Edge01SelmerImageNorm.lean) · [Norm rows](../lean/MagicSquareResearch/Edge01SelmerImageNormRows.lean)

