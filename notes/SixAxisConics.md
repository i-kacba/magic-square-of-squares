# Elliptic relations over smooth base conics

Let \(E:Y^2=X^3-X\), \(I=\{-1,0,1\}\), and let \(T\subset E^6\) be the surface in [CubeTransfer](CubeTransfer.md) with row abscissae \(R_i=r+it\) and column abscissae \(C_j=(r+j)/t\). Let \(D\) be a smooth irreducible conic in the projective base \([r:t:z]\), meeting the affine chart at a real point with the nine \(L_{ij}=r+it+j\) distinct and of one strict sign. The result also applies to a complex conic through such a real point.

**Theorem.** On every component of \(T\) over \(D\) that meets the admissible open, the constant elliptic relations have rank at most one over \(\mathbb Z[i]\). The complete list in normalized coordinates is below. On each listed conic the relation is supported on the indicated pair and generates the module of constant relations. Every other admissible smooth conic has rank zero. In particular there is no anomalous curve of \(T\) with such a conic as its base image, for the \(s=2\) anomalous locus in \(E^6\).

## Normalization and the list

Reversing one axis and applying the CM unit \([i]\) to the necessary elliptic coordinates allows \(t>0\) at the point. Replacing \(r\) by \(-r\), reversing both indices and applying \([i]\) to all coordinates then makes all \(L_{ij}>0\). Explicitly, \(t\mapsto-t\) sends the row abscissae to \(R_{-i}\) and the columns to \(-C_j\), and \(r\mapsto-r\) sends the rows to \(-R_{-i}\) and the columns to \(-C_{-j}\). Both transformations preserve the relation rank. In the normalized chart admissibility is \(r>1+t\), \(t>0\), with \(t\notin\{1/2,1,2\}\) to avoid collisions. All six abscissae are \(>1\) at the point.

Write \(H(X)=(X+1)/(X-1)=1+2/(X-1)\) and \(A=(1,0)\in E[2]\). In the table \(P,P'\) are the indicated elliptic points and \(\varepsilon\) is a sign constant on the component.

| Conic equation | Range | Abscissae | Elliptic relation |
| --- | --- | --- | --- |
| \(F_{ik}=(r+it-1)(r+kt-1)-2=0\) | \(i<k\) | \(R_k=H(R_i)\) | \(P'-[\varepsilon]P=A\) |
| \(G_{jl}=(r+j-t)(r+l-t)-2t^2=0\) | \(j<l\) | \(C_l=H(C_j)\) | \(P'-[\varepsilon]P=A\) |
| \(M_{ij}=(r+it-1)(r+j-t)-2t=0\) | \((1+i)(1+j)<2\) | \(C_j=H(R_i)\) | \(P'-[\varepsilon]P=A\) |
| \(J_{ij}=r+j-t(r+it)=0\) | \(i\ne j\) | \(C_j=R_i\) | \(P'-[\varepsilon]P=O\) |

All 18 conics in the table are different and each is smooth, irreducible and meets the normalized admissible open. This is a geometric list of relations.

## Common characters and degrees

The normalization of \(D\) over \(\mathbb C\) is \(\mathbb P^1\). Each abscissa is a nonconstant rational function of degree one or two. Indeed each is the ratio of two independent linear forms on the plane, restricting to two binary quadratics. They have one common zero if the center of the projection lies on \(D\), and none otherwise. At a smooth point at most one of the two independent lines in the pencil is tangent, so the common zero has multiplicity one. No abscissa is constant because that would put \(D\) in a line.

As in [SixAxisLines](SixAxisLines.md), the function field of any component over the admissible open is a splitting field over \(K=\mathbb C(D)\) of the six quadratics. Each ordinate generates a nontrivial sign character: a trivial one would give a nonconstant map from \(\mathbb P^1\) to \(E\). Equal characters are precisely equal radicand square classes. For a character \(\chi\), the common quadratic function field defines a smooth projective double cover \(D_\chi\to D\), with involution \(\iota\). Each point in its block defines a map \(f_k:D_\chi\to E\) with \(f_k\circ\iota=-f_k\). The degree square for the abscissa maps has vertical degrees two, so \(\deg f_k=\deg X_k\).

The differential projectors separate constant elliptic relations into relations within character blocks. In detail, the pullback of \(dX/Y\) by each nonconstant coordinate is nonzero in characteristic zero and transforms by its sign character. Differentiating a relation and projecting onto a character gives a zero invariant differential for that block's sum. A map from a smooth curve to \(E\) with zero differential in characteristic zero is constant. The function field calculation is valid on every component. The coordinate maps extend to the smooth projective model by properness, and a relation on the closure restricts to the same relation at the generic point.

For an abscissa of degree \(d\), the odd branch support is computed by pulling back the four branch values \(0,\pm1,\infty\) of \(E\to\mathbb P^1\) and keeping points with odd multiplicity. For \(d=1\) the support has four points and \(D_\chi\) has genus one. For \(d=2\), let \(m\) of the two critical values belong to these four. Each such value removes two from the count. The support has \(8-2m\) points and the genus is \(3-m\). In particular all degrees in a block of genus two or three are two.

## Dependent pairs

Suppose \(f,g:D_\chi\to E\) satisfy a nontrivial constant relation. Translate both maps to vanish at the same chosen source point. Their relation becomes \([a]f+[b]g=0\) with \(a,b\in\mathbb Z[i]\) nonzero. Divide both coefficients by their Gaussian gcd. The resulting sum takes values in the finite kernel of the gcd endomorphism, so it is constant and still vanishes at the chosen point. For coprime \(a,b\), choose \(s a+t_0 b=1\) and set \(h=[t_0]f-[s]g\). Then \(f=[b]h\) and \(g=[-a]h\), with
\[
\deg f=N(b)\deg h,\qquad \deg g=N(a)\deg h.
\]
This construction uses \(\mathbb Z[i]=\operatorname{End}(E)\) of the target alone.

For degrees \(2,2\), the two norms are both one or both two. Two Gaussian integers of norm two are both divisible by \(1+i\), contradicting coprimality. Thus the original maps have \(g=[u]f+Q\) for a unit \(u\). In genus one this proves that the two isogenies share a kernel after choosing the source origin, even if the source has \(j\ne1728\). The involution negates both original maps, so \(2Q=0\). Units and translations by \(E[2]\) act on \(X\) through Möbius transformations. Two degree-two abscissae equivalent by Möbius transformation have the same base-point-free two-dimensional pencil of binary quadratics. The six pencils, with \(\mathcal R,\mathcal T,\mathcal Z\) the binary quadratics obtained from the plane coordinates, are
\[
\langle \mathcal R+i\mathcal T,\mathcal Z\rangle,\qquad
\langle \mathcal R+j\mathcal Z,\mathcal T\rangle.
\]
Here \(\mathcal R,\mathcal T,\mathcal Z\) are a basis. The row pencils are all distinct, the column pencils are all distinct, and a row pencil omits \(\mathcal T\), which is in every column pencil. These distinct pencils exclude a dependent pair of degree \(2,2\).

For degrees \(1,2\), the larger degree map must be \([u(1+i)]f+Q\) after restoring the translations, and again \(Q\in E[2]\). The addition formula gives
\[
X([1+i]P)=-\frac{i}{2}\bigl(X(P)-1/X(P)\bigr).
\]
At the normalized real point this is nonzero and purely imaginary. The unit changes the abscissa by at most a sign. A real invertible Möbius transformation preserves the complement of the real projective line, so translating by \(Q\) cannot give the real abscissa of the other map. This excludes every mixed-degree dependent pair.

For degrees \(1,1\), again \(g=[u]f+Q\) with \(Q\in E[2]\). The abscissa formulas for \(Q=O,(0,0),(1,0),(-1,0)\) are respectively
\[
X,\quad -1/X,\quad (X+1)/(X-1),\quad (1-X)/(X+1).
\]
A unit can multiply each by \(+1\) or \(-1\). On \(X>1\), the only outputs \(>1\) are \(X\) and \(H(X)\), both with positive unit sign on the abscissa. Equality of abscissae within one axis is impossible as \(t\ne0\) and the indices are distinct. For the other possibilities, imposing the abscissa relation gives exactly one of the four polynomial equations in the table. Conversely each such abscissa identity on the conic gives the indicated elliptic relation on each component, because two points with the same abscissa differ by a sign and \(A=-A\).

## Equal characters for two degree-two maps of one axis

It remains to exclude larger blocks even when no pair in such a block is dependent. Two degree-two maps in genus one are always dependent: after translating they are isogenies, and the dual of the first gives a relation with the second over \(\operatorname{End}(E)\). Now consider two row abscissae \(x=R_i,y=R_k\) of degree two on a block of genus two or three. Their different indices make \(x,y\) affine linear coordinates on the plane. The line at infinity is their common pole divisor. The conic equation in these coordinates has nonzero coefficients of \(x^2\) and \(y^2\), since neither projection center is on the conic. For two columns the projective transposition \([r:t:z]\mapsto[r:z:t]\) reduces to rows and preserves positivity of the normalized point.

**Six finite branch points.** In genus three the common pole divisor is transverse and contributes two of eight points. In genus two with tangent line at infinity it contributes none of six. In both cases each of the three parallel lines \(x=-1,0,1\) and each of the three \(y=-1,0,1\) meets the finite odd support in two points. Equality of supports puts all six points in the grid \(I^2\), with one missing entry \(m(x)\) for each row and with \(m\) a permutation of \(I\).

Write the conic equation as \(A_2x^2+Bxy+C_2y^2+D_1x+E_1y+F_0=0\). For \(x\in I\), the two attained values of \(y\) sum to \(-m(x)\), so \(Bx+E_1=C_2m(x)\). Hence the permutation is affine and is \(m(x)=\pm x\). The equation at \(x=0\) has roots \(\pm1\), giving \(F_0=-C_2\). At \(x=\pm1\) one root is \(y=0\), giving \(D_1=0\) and \(A_2=C_2\). The conic is \(x^2+y^2\pm xy=1\). At the admissible point \(x,y>1\), both forms exceed one. For the minus sign use \(x^2+y^2-xy=(x-y)^2+xy\).

**Four finite branch points.** In genus two with transverse line at infinity the two common simple poles contribute two of six points. Each abscissa has exactly one tangent line among its three finite branch-value fibers. Call their values \(a,b\in I\). The finite odd support is all four corners of \((I\setminus\{a\})\times(I\setminus\{b\})\). Write \(p(x)=(x-x_1)(x-x_2)\) and \(q(y)=(y-y_1)(y-y_2)\) for the corresponding coordinate pairs, with half-gaps \(h_x,h_y\). Evaluating a general quadratic at the four corners and taking the mixed difference gives zero \(xy\) coefficient. The conic equation then has the form \(A_2p(x)+C_2q(y)=0\). The two tangencies give
\[
A_2p(a)=C_2h_y^2,\qquad C_2q(b)=A_2h_x^2.
\]
Thus \((p(a)/h_x^2)(q(b)/h_y^2)=1\). Each ratio is \(-1\) for missing value zero and \(8\) otherwise. Both missing values must be zero, and the tangencies give \(C_2=-A_2\). The equation becomes \(x^2-y^2=0\), contradicting irreducibility.

Therefore every block of genus two or three contains at most one row and one column, and such a pair is independent by the degree-\(2,2\) argument. In genus one all maps in a block are pairwise dependent. The pair classification forces any non-singleton block there to consist entirely of degree-one maps.

## Distinctness and admissibility of the pair conics

The coefficients, in order \(r^2,rt,t^2,r,t,1\), are
\[
\begin{array}{c|rrrrrr}
F_{ik}&1&i+k&ik&-2&-i-k&-1\\
G_{jl}&1&-2&-1&j+l&-j-l&jl\\
M_{ij}&1&i-1&-i&j-1&ij-1&-j\\
J_{ij}&0&-1&-i&1&0&j
\end{array}
\]
The three unordered same-axis pairs have different sums, and the two ordered-pair families are injectively indexed. The first three rows have \(r^2\) coefficient one. Their vectors are pairwise disjoint across the families: \(F,G\) differ in \(rt\), equality of \(F,M\) would force \(j=-1\) but give different constants, and equality of \(G,M\) would force \(i=-1\) but give different \(t^2\) coefficients. The \(J\)'s have no \(r^2\) term and are normalized by their \(r\) coefficient. So no two distinct candidates are proportional.

Each \(F\) is an irreducible affine product hyperbola in the independent coordinates \(R_i,R_k\). For small \(t>0\), its solution with \(r-1\) near \(\sqrt2\) has \(r>1+t\). Transposing gives both assertions for \(G\). For \(M\), put \(p=1+i\), \(q=1+j\) and \(\delta=r-1-t\). Its equation becomes \((\delta+pt)(\delta+q)=2t\). For \(t>0\) it has a positive root precisely when \(pq<2\), since the left side is strictly increasing for positive \(\delta\), starts at \(pqt\) and is unbounded. The discriminant as a quadratic in \(r\) is \((pt-q)^2+8t\), which is linear if \(p=0\). For \(p\ne0\) its polynomial discriminant is \(64-32pq\). Thus it is nonsquare when \(pq<2\), and these six \(M\)'s are irreducible. Finally \(J\) is linear in \(r\) and is irreducible precisely when \(i\ne j\) since the two coefficients in \(\mathbb C[t]\) have a common root only at \(t=1,j=i\). Its equation in \(\delta\) is \((1-t)\delta=pt^2-q\). For \(p>q\) take \(t<1\) near one, and for \(q>p\) take \(t>1\) near one. When \(p=q\) there is no admissible solution. In each positive range \(t\) can avoid the collision values.

A smooth irreducible conic contained in one of these quadratic equations has that equation up to scalar. Consequently there is at most one dependent pair across the entire component, and every genus-one block has size at most two. This also handles all multivariate relations: every block has size at most two and any two-term contribution uses the unique pair in the list. If the relation is \(P'-[\varepsilon]P=Q\), then \([\alpha]P+[\beta]P'\) can be constant only if \(\alpha+\varepsilon\beta=0\), since \(P\) is nonconstant and a nonzero elliptic endomorphism is finite. Thus the displayed relation generates the integral Gaussian relation module on the component. An ambient coset of codimension at least two supplies two independent constant relations by Poincaré reducibility for powers of \(E\), as in [SixAxisLines](SixAxisLines.md). This proves the claimed exclusion for conics. It leaves base curves of degree at least three, and gives no decision about full-square existence on conics.

## Verification scope

The geometric arguments about the double covers, ramification, pencil comparison, and the two elliptic maps are written above. [SixAxisConics.lean](../lean/MagicSquareResearch/SixAxisConics.lean) checks the finite grid and rectangle eliminations, projective coefficient distinctness and the count of 18, the coprime equal-degree norm obstruction, and the abscissa calculations and real inequalities used to exclude mixed degrees and select torsion translates. [Lean audit](../evidence/logs/SixAxisConics.log)
