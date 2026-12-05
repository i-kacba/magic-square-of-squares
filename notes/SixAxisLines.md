# Curves over base lines on the two-axis surface

Put \(E:Y^2=f(X)=X^3-X\) and \(I=\{-1,0,1\}\). The row coordinates \(P_i\) and column coordinates \(Q_j\) on the surface \(T\subset E^6\) in [CubeTransfer](CubeTransfer.md) have abscissae
\[
X(P_i)=r+it,\qquad X(Q_j)=(r+j)/t,\qquad L_{ij}=r+it+j.
\]
Use the affine base open \(U\) where \(t\) and the nine \(L_{ij}\) are nonzero. A base point is **admissible** here if \(r,t\) are real, the nine \(L_{ij}\) have one strict sign, and they are pairwise distinct. An admissible full square gives such a point: its positive entries, divided by the common nonzero row step \(b\), are \(L_{ij}\). In particular \(t\ne\pm1\), since either value repeats an entry.

**Line theorem.** Let \(C\subset T_{\mathbb C}\) be an irreducible curve through a lift of an admissible base point, with image dense in an affine line in \((r,t)\). If all six abscissae vary on that line, \(C\) lies in no proper coset. If one abscissa is constant, every constant elliptic relation uses that coordinate alone. In particular no such curve is contained in a coset of codimension at least two in \(E^6\). The statement applies to complex base lines through the real point.

## Odd orders on the base line

Work in \(K=\mathbb C(s)\), the function field of the line, with \(s=t\) on \(r=ut+v\) and \(s=r\) on \(t=\tau\). For each moving abscissa the finite points of odd order of its radicand form a nonempty set. The sets are pairwise different among the moving coordinates. An odd order obstructs a square, and a point of odd order in exactly one of two radicands obstructs equality of their square classes in \(K^\times/K^{\times 2}\). Thus finite points suffice even when there is also an odd order at infinity.

For the kernel certificate, each moving abscissa is written as \(N/D=(as+b)/(cs+d)\) with \(ad-bc\ne0\). The identity \(D^4 f(N/D)=N(N-D)(N+D)D\) clears the denominator by a square. The determinant makes each factor nonzero and keeps the finite roots pairwise disjoint. The numerator therefore has root multiplicity one exactly at the finite preimages of \(0,\pm1,\infty\). If its quotient by another such numerator is a square in \(K\), clearing a rational square root's numerator and denominator shows that the two root multiplicities have the same parity at every finite point.

**Nonvertical lines with \(v\notin I\).** A row with \(u+i\ne 0\) has three simple zeros
\[
-\frac{v+j}{u+i}\quad(j\in I).
\]
Its radicand is a cubic polynomial. Its finite odd support omits \(0\), and its zero sum is \(-3v/(u+i)\). The sums distinguish all moving rows because \(v\ne0\).

A column has \(X=u+(v+j)/t\), and its radicand is \(t^{-3}\prod_{i\in I}((u+i)t+v+j)\). As \(v+j\ne0\), its order at \(t=0\) is \(-3\). Other finite odd points are simple nonzero zeros, namely the reciprocals of the nonzero elements of
\[
S_j=\left\{-\frac{u+i}{v+j}:i\in I\right\}.
\]
Thus every moving column is distinguished from every moving row by \(0\). Equality of two column supports would give equality of \(S_j,S_{j'}\): invert their nonzero members and add \(0\) exactly when \(u\in I\), which is the same condition for both columns. The sums of \(S_j\) are \(-3u/(v+j)\), so equality when \(u\ne0\) forces \(j=j'\). When \(u=0\), the sets are \(\{0,\pm1/(v+j)\}\) and equality forces \(v+j=\pm(v+j')\). In this last case \(r=v\) is a constant row. More generally, if \(u\in I\), row \(i=-u\) is constant and its end cells are \(v-1,v+1\). Their common strict sign at the admissible point gives \(v\in\mathbb R\) and \(|v|>1\), so all \(v+j\) have that sign. Equality up to sign again forces \(j=j'\). This covers the two moving rows and three moving columns when a row is constant. Its radicand \(f(v)\) is a nonzero constant.

**Nonvertical lines with \(v\in I\).** If also \(u\in I\), the cell \(L_{-u,-v}\) vanishes identically, so the line misses \(U\). Otherwise transpose, using \((r',t')=(r/t,1/t)\), which swaps the two axis triples and takes the line on \(t\ne0\) to \(r'=v t'+u\). The transposed cells are \(L_{ji}/t\), still distinct and of one strict sign. This reduces to the preceding case with one constant row in the transposed coordinates. The original constant coordinate is a column.

**Vertical lines \(t=\tau\).** Here \(\tau\ne 0,\pm1\). As functions of \(r\), the row odd supports are \(\{-i\tau-1,-i\tau,-i\tau+1\}\), and the column odd supports are \(\{-j-\tau,-j,-j+\tau\}\). All zeros are simple. In a triple \(\{c-d,c,c+d\}\) with \(d\ne0\), the sum \(3c\) and the sum of squares \(3c^2+2d^2\) recover \(c,d^2\). Centers distinguish triples within each axis, while squared steps \(1,\tau^2\) distinguish the two axes.

The same-sign assumption matters. On \(r=1/2\), for example, the middle row is constant and \(X(Q_{-1})=-X(Q_0)\), so \(Q_{-1}=[\pm i]Q_0\) on each component, with a fixed sign on that component. These two relations give codimension two. At \(t=3\) the nine cells are nonzero and distinct but have mixed signs.

## Components, differentials and cosets

Over \(U\), \(T\) is given by the six equations \(Y_k^2=g_k\), with
\[
g_{P_i}=\prod_{j\in I}L_{ij},\qquad
g_{Q_j}=t^{-3}\prod_{i\in I}L_{ij}.
\]
In this chart the row abscissae recover \(r,t\), and all six radicands are units. Each equation gives a finite étale algebra since \(2Y_k\) is a unit. The restriction to a line through \(U\) is still finite étale over its open part. The given curve meets this chart and is generically a component of this restriction. Its function field \(F\) is generated over \(K\) by a choice of each square root. It is the splitting field of the six quadratics, hence Galois. This describes each component even if multiplying some radicands gives a square and constrains which signs may change independently. A constant nonzero radicand just makes that coordinate constant on each component.

For \(G=\operatorname{Gal}(F/K)\), write \(\chi_k(\sigma)=\sigma(Y_k)/Y_k\). A character is trivial precisely when \(Y_k\in K\). Two characters are equal precisely when \(Y_k/Y_\ell\in K\). Therefore the odd supports above give pairwise distinct nontrivial characters for all moving coordinates on every component. No independence of the whole list of square classes is needed.

In \(\Omega^1_{F/\mathbb C}\), let \(\omega_k=dX_k/Y_k\), the pullback of a nonzero invariant differential of \(E\). It transforms by \(\chi_k\). For moving rows on \(r=ut+v\), \(dX_k=(u+i)\,dt\), and for moving columns \(dX_k=-(v+j)t^{-2}\,dt\). For vertical lines the corresponding expressions are \(dr\) and \(\tau^{-1}dr\). The displayed coefficients for moving coordinates are nonzero, and \(ds\ne0\) in the function field since \(s\) is transcendental and \(F/K\) is finite separable. Thus the moving pullbacks are nonzero. A constant twist factor rescales \(Y_k\) by a nonzero constant over \(\mathbb C\), preserving its character and nonvanishing of the pullback. The constant coordinate, when present, has zero pullback.

The endomorphism ring of \(E_{\mathbb C}\) is \(\mathbb Z[i]\) and its action on the invariant differential is faithful. In the chosen model \([i](X,Y)=(-X,iY)\) acts by multiplication by \(i\). By additivity of invariant differentials, a relation \(\sum_k[\alpha_k]P_k=Q\) with constant \(Q\), using \(P_k\) for any of the six coordinates, implies \(\sum_k\alpha_k\omega_k=0\). For each moving \(k\), apply the projector \(|G|^{-1}\sum_{\sigma\in G}\chi_k(\sigma)\sigma\). A nontrivial sign character sums to zero over \(G\), by pairing with an element on which it is negative. The projector thus gives \(\alpha_k\omega_k=0\), and \(\alpha_k=0\).

For a coset \(p+B\subset E^6\), the space of homomorphisms \(E^6\to E\) vanishing on \(B\), tensored over \(\mathbb Z[i]\) with \(\mathbb Q(i)\), has dimension \(6-\dim B\). Indeed, Poincaré reducibility gives an isogeny from a complementary abelian subvariety of \(E^6\) onto \(E^6/B\), and every abelian subvariety of a power of \(E\) is isogenous to a power of \(E\). Clearing denominators supplies \(6-\dim B\) independent constant relations on the coset. The preceding differential calculation allows zero independent relations in the six-moving case and at most one in the five-moving case.

The calculation takes place at the generic point of a curve meeting the admissible open. Passing to its closure cannot introduce a relation there. On a smooth projective model the coordinate maps extend by properness of \(E\), and their invariant differentials pull back regularly, including above ramification and at the boundary. Curves supported entirely in the boundary do not meet an admissible lift. A curve through such a lift also cannot map to a single base point, by finiteness over \(U\).

## Verification scope

[SixAxisLines.lean](../lean/MagicSquareResearch/SixAxisLines.lean) checks the finite steps over an arbitrary field of characteristic zero and uses real inequalities for the exceptional case.

- The `*Support_ne*` theorems check every pair type for the indicated hypotheses. The `*_branch_support` theorems identify these supports with the branch sets of the actual moving Möbius abscissae. The comparisons are parameter-uniform.
- `branchPoly_order`, `mobiusRadicand_not_square` and `square_quotient_forces_same_support` connect the computations to square classes of the actual radicands in `RatFunc`. The Lean implication for a square quotient applies to every pair of moving abscissae using the corresponding support inequalities.
- `abs_gt_one_of_endpoint_sign`, `exceptional_no_opposite_shifts` and `transpose_line` give the exceptional real inequalities and the transposition identity. `character_coefficients_zero` proves the abstract linear separation of eigenspaces for distinct characters, using Dedekind's independence of characters.

The component and Galois description, application of the character lemma to the elliptic differentials, coset dimension, and boundary argument are written. [Lean audit](../evidence/logs/SixAxisLines.log)

This excludes anomalous curves with linear base image through an admissible lift. It leaves nonlinear base curves and the resulting rank and bounded-height questions open. It gives no decision about existence of full squares on individual lines.
