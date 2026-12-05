# Geometric finiteness of the A/C EFE determinants

Work with Gaussian generators \(a,c\) of distinct odd prime norms \(p,r\), and with the exact error columns in [EFEFullPrime](../lean/MagicSquareResearch/EFEFullPrime.lean). The sign triples below use ordinary signs in the stripped frame. The proof covers every sign triple of A and C at every height.

**Finiteness theorem.** There are only finitely many admissible pairs \((p,r)\) satisfying the A or C EFE determinant, for any sign triple. In each case the determinant maps every admissible pair to a point of a smooth geometrically integral curve of genus \(6\) or \(9\) over the fixed number field \(\mathbb Q(i)\). Faltings gives finitely many points on that projected curve. The map has at most two torus preimages per point, and each phase determines finitely many primitive Gaussian generators. The existing full-prime reconstruction then gives finitely many \(q\). This finiteness argument only uses the projected genus and the finite fibers.

## Exact aligned equations

Over \(K=\mathbb Q(i)\) set
\[
x=(a/\bar a)^2,\quad y=(c/\bar c)^2,\qquad \iota(x,y)=(x^{-1},y^{-1}).
\]
The shared scalar of the stripped columns is \(p^4r^2\). Dividing by it gives exactly the Laurent lists in [EFEFullPrimeFactors.py](../evidence/EFEFullPrimeFactors.py):
\[
(1/(x^2y),y/x^2,x,x^2y)\quad\text{for A},\qquad
(1/(x^2y),x^2y,1/x,x^2/y)\quad\text{for C}.
\]
Write the signed errors as \(S=z_0+s z_1-t z_2\), \(T=z_0-s z_1-v z_3\) in these lists. After giving both errors the common denominator \(x^2y\), their numerators are
\[
\begin{array}{c|cc}
 & S_* & T_*\\ \hline
A & 1+sy^2-tx^3y & 1-sy^2-vx^4y^2\\
C & 1+sx^4y^2-txy & 1-sx^4y^2-vx^4.
\end{array}
\]
The determinant vanishes precisely when
\[
x^4y^2\bigl(\iota(S_*)T_*-S_*\iota(T_*)\bigr)=0.
\]
Indeed \(\iota(x^2y)\,x^2y=1\), so alignment does not change the skew cross product. The common scaling \(p^4r^2\) and the monomial used to clear reciprocals are nonzero. The signs match \(\operatorname{proj}(S,T)=\Im(\overline S T)\).

The parasitic factors \(xy=1,-1\) are impossible for distinct prime norms. Either would give \((ac)^2=\pm\overline{(ac)^2}\), contrary to `EFESaturatedAxes.coords_ne`. We use that existing exclusion. [Axial factors](../lean/MagicSquareResearch/EFESaturatedAxes.lean)

## Reduction of all sixteen sign triples

The exact aligned polynomials give the following changes of sign. The substitution \(x\mapsto -x\) changes just \(t\) for either pattern. In A, \((x,y)\mapsto(ix,iy)\) changes \((s,t,v)\) to \((-s,t,-v)\). In C, \((x,y)\mapsto(ix,-iy)\) changes \((s,t,v)\) to \((-s,t,v)\). The last two substitutions negate the cleared skew polynomial after changing the signs. They are automorphisms over \(K\) of the torus and its projective product compactification. Each preserves the union \(xy=\pm1\).

Consequently all eight A triples are covered by \(A(+,+,+)\) for \(s=v\) and \(A(+,+,-)\) for \(s\ne v\). All eight C triples are covered by \(C(-,+,+)\) for \(v=+\) and \(C(-,-,-)\) for \(v=-\). The checks below also list the two other triples that survive the separate local exclusions. For \(A(+,+,+)\) and \(C(-,-,-)\) the axial factor is \(xy+1\) with exponent one. Their transformed triples have the corresponding axial factor \(xy+1\) or \(xy-1\). The quartic projection cases have neither factor. Let \(R(x,y)\) be the remaining factor from the exact list for the specified signs. The substitution
\[
w=x^2,\qquad u=xy,\qquad P(w,u)=x^2R(x,y)
\]
is polynomial in \(w,u\) for the representatives below. In the torus the inverse is obtained by adjoining \(x^2=w\) and putting \(y=u/x\). In particular no point is lost through this monomial change. All residual polynomials in scope are anti-reciprocal in \((x,y)\), so the split curves are compatible with descent to the norm-one torus by simultaneous inversion and conjugation. This is a form over \(\mathbb Q\) split by \(K\). Geometric irreducibility and genus are properties over an algebraic closure, and the proof of finiteness may simply use the split model over \(K\).

## The projected covers

For A with \((s,t,v)=(+,+,+)\), the cleared determinant is \(-(xy+1)R(x,y)\), where the projection is
\[
P(w,u)=
w^4u+w^3(u^3-2u^2+2u-2)+w^2(-u^2+u)
+w(2u^3-2u^2+2u-1)-u^2 .
\]
The homogenization of this polynomial has bidegree \((4,3)\). Its binary cubic discriminant is \(-wH(w)\), where the ascending coefficients of \(H\) are
\[
(4,20,-24,95,-124,218,-224,313,-224,218,-124,95,-24,20,4).
\]
The exact Bézout identity in the kernel certificate makes \(H,H'\) coprime modulo \(11\). The leading coefficient remains nonzero, and \(H(0)=4\), so the discriminant has degree \(15\) and all of its finite roots are simple. Its homogeneous degree is \(4(2\cdot3-2)=16\), giving one further simple zero at \(w=\infty\).

The exact script checks the aligned identities and the transformations for all sixteen triples, and the following data for all six locally surviving triples. The four orbit representatives are included. The boundary columns are the two specialized binary forms, written in the affine coordinate \(u\). In those columns the missing top powers encode the multiplicity at \(u=\infty\).

| Pattern and signs | Degree in \(u\) | Finite discriminant degree | Good prime | \(w=0\) | \(w=\infty\) |
| --- | ---: | ---: | ---: | --- | --- |
| A \(+++\) | 3 | 15 | 11 | \(-u^2\) | \(u\) |
| A \(++-\) | 4 | 23 | 11 | \(u^3-u^2\) | \(u^2-u\) |
| A \(+--\) | 4 | 23 | 11 | \(-u^3-u^2\) | \(u^2+u\) |
| C \(-++\) | 4 | 23 | 11 | \(-u^3+u^2\) | \(-u^2+u\) |
| C \(--+\) | 4 | 23 | 11 | \(u^3+u^2\) | \(-u^2-u\) |
| C \(---\) | 3 | 15 | 13 | \(-u^2\) | \(u\) |

Here a good prime means that the discriminant keeps its entire degree after reduction and has gcd one with its derivative. Degree preservation makes the modular check a certificate of squarefreeness in characteristic zero by Gauss's lemma. Each homogeneous discriminant has degree \(4(2\deg_u P-2)\), so in each case the deficit of one certifies the simple zero at infinity. The exact log gives the discriminants and the reduction checks. [Script](../evidence/EFECoordinateGenus.py) · [CAS log](../evidence/logs/EFECoordinateGenus.py.log)

### Smoothness and geometric irreducibility

In a local parameter \(z\) of the \(w\)-line, use a coordinate on the \(u\)-line avoiding all roots at infinity in the special fiber under inspection. If the binary discriminant is nonzero, the distinct roots are smooth unramified points. At a simple zero of the discriminant there is one double root and all other roots are simple. One way to see this is to factor the monic local polynomial into clusters with distinct special-fiber roots using Hensel's lemma. Between clusters the resultants are units. A cluster of multiplicity \(m\) contributes discriminant order at least \(m-1\), since after translation its roots have valuations at least \(1/m\). The double cluster has equation \(u^2+\alpha(z)u+\beta(z)\) with \(\alpha(0)=\beta(0)=0\). Its discriminant of order one makes \(\beta'(0)\ne0\), giving a smooth point of ramification index two. A fiber polynomial whose coefficients all vanish would make the homogeneous discriminant vanish to order at least \(2\deg_u P-2\). These arguments apply also in the \(1/w\) chart. The projected curves are therefore smooth.

Over an algebraic closure, any two distinct components of a smooth curve in \(\mathbb P^1\times\mathbb P^1\) must be disjoint. The intersection pairing for bidegrees \((a,b),(c,d)\) is \(ad+bc\). Disjoint nonzero effective components would all have to be fibers of the same ruling. The total bidegrees \((4,3)\) and \((4,4)\) have both entries positive, so each projected curve is geometrically integral. Adjunction gives genus \((4-1)(\deg_u P-1)\), namely \(6\) and \(9\). Equivalently the ramification counts are \(16,24\) in covers of degrees \(3,4\) by Riemann–Hurwitz.

### Full torus residuals and compactification

Adjoining \(x^2=w\) is a genuine degree-two extension of each function field. In the displayed \(w=0\) fibers there is a simple point, at which the valuation of \(w\) equals one, so \(w\) is not a square in the function field over an algebraic closure. This proves geometric irreducibility of the full residual. The Kummer cover ramifies exactly at the odd valuations of \(w\). The cubic projections have one simple point above each of \(0,\infty\), giving two branch points and full genus \(12\). The quartic projections have two simple points above each of \(0,\infty\), giving four branch points and full genus \(19\). All other points have valuation zero for \(w\).

In the original \((x,y)\) coordinates the bidegree is \((7,3)\) or \((8,4)\). The former has arithmetic genus \(12\) and thus its closure in \((\mathbb P^1)^2\) is smooth. The latter has arithmetic genus \(21\). On the torus the cover is étale. In the chart \((x,z)\) with \(z=1/y\) at \((0,\infty)\), the lowest term is \(z(\pm x\pm z)\) with both displayed coefficients nonzero. The two tangent lines are distinct, giving an ordinary node of delta invariant one. Reciprocal symmetry gives its partner at \((\infty,0)\), and these nodes account for the whole arithmetic-geometric genus difference. The genus statements concern normalizations.

## Arithmetic consequence

Use Faltings on the smooth projected curves over \(K=\mathbb Q(i)\). Every admissible Gaussian pair maps to this fixed field. Given \(w,u\) in the torus there are at most two choices of \(x\) and then \(y=u/x\). Given \(x\), there are at most two possible ratios \(a/\bar a\). Two nonzero Gaussian integers with the same ratio differ by a rational factor. Prime norm makes their real and imaginary coordinates primitive, so for each chosen ratio the only possible ambiguity is multiplication by \(1\) or \(-1\). The same holds for \(c\). Thus the finite projected point sets suffice for the stated finiteness even before calculating the genus of the full residuals. An effective height bound and existence of a pair of distinct odd prime norms on a surviving determinant remain open in this argument.

## Verification scope

[EFECoordinateGenus.lean](../lean/MagicSquareResearch/EFECoordinateGenus.lean) checks the aligned sign changes, the A \(+++\) factorization, its identification with the original stripped frame, the saturated projection, the cubic discriminant, and the Bézout certificate over \(\mathbb F_{11}\). All sixteen aligned identifications, the five other factor and discriminant checks, and both projective boundary specializations use exact symbolic arithmetic in [EFECoordinateGenus.py](../evidence/EFECoordinateGenus.py). The smoothness criterion and the geometry are proved in writing. The arithmetic finiteness uses Faltings's theorem as an external input. [Lean audit](../evidence/logs/EFECoordinateGenus.log) · [Exact CAS audit](../evidence/logs/EFECoordinateGenus.py.log)

