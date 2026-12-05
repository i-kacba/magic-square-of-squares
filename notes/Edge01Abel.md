# Principal functions on the 24/25 edge

The affine ring used here is \(\mathbb Q[X,Y]/(Y^2-f_{01}(X))\), where
\(f_{01}(X)=3X(21-20X^2)(80-77X^2)\). The class group is mathlib's
`ClassGroup` of this ring. At a point with nonzero ordinate the ideal
\((X-x,Y-y)\) is invertible. Multiplying it by the conjugate ideal gives
the principal ideal of \(X-x\). [Affine ideals](../lean/MagicSquareResearch/Edge01AbelAffine.lean)

## Moving point and anchor

For \(x=(n/d)^2\) in the \(43\)-adic collision disk, the rational curve
equation and the residue of \(x\) make \(y\) integral at \(43\) and force
\(y\equiv\pm3\). Changing the ordinate's sign if necessary fixes the
single chart centered at \((1,3)\). In the integral formal series ring
the two point generators span the ideal of \(T-(x-1)\) on that sheet.
On the other sheet they generate the unit ideal. [Rational specialization](../lean/MagicSquareResearch/Edge01AbelPoint.lean) · [Local ideal](../lean/MagicSquareResearch/Edge01AbelLocal.lean)

On the rational affine model let \(P=(1,3)\) and \(W=(0,0)\).
The certified Cantor trace lifts each inverse and exact monic division
from the finite coefficient ring to the rational local coefficient ring.
The lifted Mumford ideal represents \(483P+W\). Dividing it by the
explicit ideal for \(P+W\) gives class \(482P\).
[Exact Cantor trace](../lean/MagicSquareResearch/Edge01AbelCantorTrace.lean) · [Anchor and period data](../lean/MagicSquareResearch/Edge01AbelExactAnchor.lean)

For an exact integral Mumford chart with \(u=X^2+bX+a,\ v=dX+c\) and
\((a,b,c,d)\equiv(0,85,1118,1551)\bmod 43^2\), Hensel's lemma and
simple-root cancellation give its two points. Their coordinates are
\((1764,562)\) and \((0,1118)\) modulo \(43^2\). The ordinates come from
the same lifted polynomial \(v\). The ordinary parameter \(X-1\) and
the branch parameter \(Y\) divide by \(43\) to residues \((41,26)\).
The ordinary forms have common constant \(1/6\) in the residue field.
At the branch point the constants are \((1/5040,0)\), using
\(dX/(2Y)=dY/f'_{01}(X)\). These exact local forms give the normalized
anchor residues \((36,14)\). [Hensel lift](../lean/MagicSquareResearch/Edge01AbelAnchorChart.lean) · [Anchor forms and periods](../lean/MagicSquareResearch/Edge01AbelAnchorPeriods.lean)

## Principal relation

A rank bound of one on the affine class group makes the class of any
moving ideal rationally dependent with a nontorsion anchor. Clearing
this relation via `ClassGroup.mk_eq_mk` produces an actual \(f\) in
the fraction field and a nonzero integer \(m\) in
\[
  A^k(f)=\bigl(I_{(x,y)}/I_{(1,3)}\bigr)^m.
\]
At the center the proposed Abel identity itself shows the anchor is
nontorsion, since its first period divided by \(43\) is a unit.
[Rational rank and principal functions](../lean/MagicSquareResearch/Edge01AbelRank.lean) · [Disk and edge endpoint](../lean/MagicSquareResearch/Edge01AbelEndpoint.lean)

For the exact anchor \(A=I_u/I_{u_*}\), the principal function can be written with
denominator a power of
\(u u_* (X-x)(X-1)\).
This follows by membership in the products of integral ideals obtained
by clearing the signed powers. The monic scaling
\((Z,W)=(4620X,4620^2Y)\) satisfies the quintic equation used by the
generic `MixedAbelGlobalResidue.exists_quintic_residue_sum`.
[Denominator support](../lean/MagicSquareResearch/Edge01AbelSupport.lean) · [Scaled residue theorem](../lean/MagicSquareResearch/Edge01AbelResidue.lean)

## Local residues and the remaining identity

The numerator and denominator chart generators give the parameter
factors in the integral series rings of the ordinary and branch disks.
The numerator contributes \(T-(X_{\mathrm{ord}}-1)\) and \(T-Y_{\mathrm{branch}}\),
respectively. The denominator contributes \(T\) in both disks.
The opposite ordinary sheet receives the unit ideal.
[Local Mumford factors](../lean/MagicSquareResearch/Edge01AbelMumfordDisks.lean)

One rational numerator and denominator represent the principal function
on both localized disk rings. The cleared affine ideal equality fixes
the factors with their signed multiplicities. In each chart the
logarithmic derivative is a regular term plus the simple poles from
these factors. The rational numerator also satisfies the weight bounds
at infinity obtained from the quadratic norm and the cleared relation.
[Disk restrictions](../lean/MagicSquareResearch/Edge01AbelDiskRelation.lean) · [Logarithmic derivatives](../lean/MagicSquareResearch/Edge01AbelDiskLog.lean) · [Weights at infinity](../lean/MagicSquareResearch/Edge01AbelPrincipalNorm.lean)

## Normalization and finite logarithms

A common scalar \(c\in\mathbb Q_{43}^{\times}\) normalizes the rational
principal function on the two disks. The numerator and denominator of the
normalized function reduce to the same generically nonzero function on
the special fibre. Their difference is divisible by \(43\). Weierstrass
preparation then gives a distinguished denominator and a convergent
exterior inverse on each circle, chosen to enclose the actual poles.
The Gauss norm of \(f/c-1\) on each circle is at most \(1/2\).
[Common normalization](../lean/MagicSquareResearch/Edge01AbelNormalization.lean) · [Local fractions](../lean/MagicSquareResearch/Edge01AbelPreparedCharts.lean) · [Annular bounds](../lean/MagicSquareResearch/Edge01AbelAnnularBounds.lean)

The actual finite logarithm has an annular Cauchy expansion representing
the same rational polynomial \(L_j(f/c-1)\) on both disks. Its derivative
has the signed polar coefficients of \(df/f\) minus an error from
\((-(f/c-1))^j df/f\). At coefficient \(-n-2\) the error is bounded by
\(2^{-j}B R^{n+2}\) with \(R<1\). The annular residue is the coefficient
of \(T^{-1}\) after multiplying by the integral series of the form.
The two residues tend in sum to \(k\,43L_i-mI_i\) for each form. This
also covers coincident points. On the opposite ordinary sheet the
same normalized finite logarithm is regular and its annular residue
vanishes. [Opposite sheet](../lean/MagicSquareResearch/Edge01AbelOppositeResidue.lean) ·
[Actual logarithm](../lean/MagicSquareResearch/Edge01AbelActualLog.lean) ·
[Error and limit](../lean/MagicSquareResearch/Edge01AbelLogError.lean) · [Residue pairing](../lean/MagicSquareResearch/Edge01AbelReciprocity.lean)

## Global residue comparison

Use \(Z=4620X,\ W=4620^2Y\), so the two forms have scaled weights
\(4620\) and \(Z\). The denominator splits over \(\mathbb Q_{43}\)
into the exact Mumford abscissae, the two centers, and the moving
abscissa. The localization inverts their product, retaining repeated
factors. The same polynomial \(L_j(f/c-1)\) in that localization maps
to the global rational coefficient pair and to its annular expansions.
[Split support](../lean/MagicSquareResearch/Edge01AbelTraceSupport43.lean) · [Logarithm transport](../lean/MagicSquareResearch/Edge01AbelLocalLogTransport.lean)

On the ordinary chart the two sheets combine to give the trace differential.
The conjugate sheet is regular. On the branch chart the even term
has zero residue and the odd term gives half the trace pullback.
A support factor over this chart pulls back to both ordinate factors.
At zero ordinate this gives a square and residue two. The shared partial
fractions retain pole orders and only the simple pole terms contribute.
[Chart identities](../lean/MagicSquareResearch/Edge01AbelFormTrace.lean) ·
[Pullback of poles](../lean/MagicSquareResearch/Edge01AbelPolePullback.lean) · [Trace comparison](../lean/MagicSquareResearch/Edge01AbelTraceLocalization.lean)

The global line residue sum is zero for both weights, since the
imaginary coefficient has order at least three in \(1/Z\) at infinity.
This proves `FiniteResidueSum43` and `principal_abel_exact43`.
`edge_collision_exact43` uses the Selmer dimension and obstruction
hypotheses and the independent comparison
`Module.rank ℤ DivisorClass ≤ (r : Cardinal)`.
[Global line sum](../lean/MagicSquareResearch/Edge01AbelGlobalLineSum.lean) · [Abel proof and edge endpoint](../lean/MagicSquareResearch/Edge01AbelClosed43.lean)

## Verification

The Lean checks ran on the verification machine. Each audited theorem uses `propext`, `Classical.choice`, and `Quot.sound` only. The source and log digests agree on both hosts. [SHA-256 manifest](../evidence/Edge01Abel.sha256)
