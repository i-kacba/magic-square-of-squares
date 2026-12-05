# Finite generation and the mixed Kummer height

Let \(J_{\mathrm{aff}}\) be the affine ideal class group for
\(Y^2=g(X)=X(X^4-16X^3+126X^2+80X+1)\).
The reduced Mumford chart \((u,v)\) of every class exists and is unique.
The theorem `moduleFinite_affinePicard` proves `Module.Finite ℤ AffinePicard`
using the proved four cosets and the concrete duplication certificate.
[Final theorem](../lean/MagicSquareResearch/MixedMordellWeilFinite.lean) · [Lean audit](../evidence/logs/MixedMordellWeilFinite.log)

## Library and literature

The pinned Mathlib provides `AddGroup.fg_of_descent` in
`Mathlib.GroupTheory.Descent`, rational Northcott for `Height.logHeight₁`
in `Mathlib.NumberTheory.Height.NumberField`, and projective height in
`Mathlib.NumberTheory.Height.Projectivization`. The projectivization
Northcott instance is listed as a TODO in `Mathlib.NumberTheory.Height.Northcott`.
There is no genus-two Jacobian Mordell–Weil theorem in the pinned
library. The modules under `AlgebraicGeometry.EllipticCurve.Jacobian`
implement a coordinate system for elliptic curves.

Flynn and Smart describe the infinite descent using Kummer height
bounds. Müller describes the classical coordinates and the duplication
and biquadratic forms. Müller and Stoll define the naive height as the
logarithmic projective height of those coordinates, state bounded
comparison with the quadratic canonical height, and in Remark 3.2
explain the bound for duplication using a homogeneous ideal
certificate. [Flynn and Smart (1997)](https://doi.org/10.4064/aa-79-4-333-352) ·
[Müller, §2](https://ar5iv.labs.arxiv.org/html/0910.2589#S2) ·
[Müller and Stoll, introduction and §3](https://ar5iv.labs.arxiv.org/html/1603.00640)

## Checked coordinates and Northcott

For \(u=X^2-sX+p\) and \(v=a+bX\), the coordinate vector is
\[
  (1,s,p,b^2-80-126s+16s^2-s^3+sp).
\]
The lower-degree vectors are \((0,1,x,x^2)\) for \(u=X-x\) and
\((0,0,0,1)\) for the identity. The fourth coordinate in degree two
comes from the polar numerator
\(F_0=s+160p+126sp-32p^2+sp^2\).
Here the degree-five term is \(sp^2\), as follows also from
\(F_0(x,x)=2g(x)\) when written in the two abscissae.

Equality of normalized tuples gives equality of \(u\) and, in degree
two, of \(b^2\). The difference of the two squared ordinate polynomials
is then of degree below \(\deg u\) and is divisible by \(u\). Thus the
ordinate polynomials agree up to sign, so every tuple fiber has at
most two classes. Each tuple has some coordinate equal to one, so
the one-coordinate heights are bounded by its projective height.
Rational Northcott and finite fibers give `northcott_kummerHeight`.
[Coordinates](../lean/MagicSquareResearch/MixedMordellWeilCoordinates.lean) ·
[Polar identity on a split chart](../lean/MagicSquareResearch/MixedMordellWeilPolar.lean) ·
[Northcott](../lean/MagicSquareResearch/MixedMordellWeilHeight.lean)

## Descent and height certificates

The kernel checked the conditional descent theorem
`moduleFinite_of_kummer_estimates` and the height interfaces in
`MixedMordellWeilPolynomial`. A `DuplicationCertificate` identifies the
quartic values with the coordinates of the double up to a common
nonzero scalar. Its homogeneous Bézout identities recover powers of
the input coordinates, giving the lower height bound
\(4h(x)-C\le h(2x)\). A biquadratic translation certificate also
gives a height bound through the symmetric tensor of the sum and
difference. [Descent](../lean/MagicSquareResearch/MixedMordellWeil.lean) ·
[Polynomial certificates](../lean/MagicSquareResearch/MixedMordellWeilPolynomial.lean)

## Uniform translation and descent

The theorem `moduleFinite_of_affine_translation` uses power-of-two descent.
A bound \(h(t+x)\le Lh(x)+D_t\) with one finite \(L\) for every \(t\)
suffices. Iteration of the duplication bound yields
\(4^n h(x)-C_n\le h(2^n x)\). The four representatives in
`MixedKummerPicard.affine_four_cosets` give finitely many representatives
modulo \(2^n\) by using their base-two digits. Taking \(4^n>L\) gives the
strict inequality required by `AddGroup.fg_of_descent\).

The Mumford coefficients have height bounded by the input Kummer
height. For a quadratic chart use
\(b^2=\kappa_4+80+126s-16s^2+s^3-sp\) and
\(a^2=\mathrm{rem}_0(s,p)+pb^2\). For a linear chart use \(a^2=g(x)\).
The chart for zero is constant. Finite rational arithmetic in bounded
degrees preserves a linear bound, including polynomial long division
and extended Euclidean division. The two input heights are added.
[Chart heights](../lean/MagicSquareResearch/MixedMordellWeilChartHeight.lean) ·
[Polynomial division](../lean/MagicSquareResearch/MixedMordellWeilPolynomialHeight.lean) ·
[Extended Euclidean division](../lean/MagicSquareResearch/MixedMordellWeilGCDHeight.lean)

To identify the computed sum chart, use the monic common factor
\(d=e u_A+f u_B+h(v_A+v_B)\) and set
\[
  W=e(u_A/d)v_B+f(u_B/d)v_A+h((g+v_Av_B)/d).
\]
The following element belongs to the product of the two ideals.
\[
  d(Y-W)=e u_A(Y-v_B)+f u_B(Y-v_A)-h(Y-v_A)(Y-v_B).
\]
The composition ideal identity then gives congruence with its
ordinate. One reduction suffices when the composed degree is three
or four. This handles the zero chart and shared abscissa factors.
`uniform_translation_bound` proves the resulting height estimate on the
rational ideal classes. `affine_moduleFinite_of_duplication` applies it to
finite generation given a duplication certificate.
[Sum formula](../lean/MagicSquareResearch/MixedMordellWeilCantorFormula.lean) ·
[Translation wrapper](../lean/MagicSquareResearch/MixedMordellWeilTranslation.lean)

## Verification

Lean 4.33.1 checked the final theorem with `propext`, `Classical.choice`,
and `Quot.sound`. The workspace used FC revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
[Translation audit](../evidence/logs/MixedMordellWeilTranslation.log) ·
[Duplication audit](../evidence/logs/MixedKummerDuplicationCertificate.log) ·
[Finite generation audit](../evidence/logs/MixedMordellWeilFinite.log)

