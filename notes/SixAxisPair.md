# Two-coordinate elliptic relations in arbitrary base degree

Let \(E:Y^2=X^3-X\), \(I=\{-1,0,1\}\), and \(T\subset E^6\) be the two-axis surface of [CubeTransfer](CubeTransfer.md). Write \(R_i=r+it\), \(C_j=(r+j)/t\), and \(L_{ij}=r+it+j\). Work through a real admissible base point: \(t\ne0\) and the nine \(L_{ij}\) are nonzero, distinct and of one strict sign. As in [SixAxisConics](SixAxisConics.md), reversing axes and using CM units on the ordinate model lets us assume \(t>0,\ r>1+t\) at that point. All six abscissae are then \(>1\). The curve and its cosets may be complex.

**Theorem.** On an irreducible lifted curve through such a point, at most one independent constant elliptic relation can be supported on a pair of coordinates. This is uniform in the degree and genus of the base curve. If an anomalous curve has a pair relation, it must also have a relation with at least three nonzero coefficients in a different character block. That block's common double cover has genus at least two.

Full-square existence and anomalies involving an additional relation on at least three coordinates remain open under this argument.

## The base curve of a pair relation

A curve through the admissible open cannot have constant base image, by finiteness of the chart over \((r,t)\). If any of its abscissae is constant, the base is a line and [SixAxisLines](SixAxisLines.md) applies. Assume all six abscissae vary. Let \(B\) denote the smooth projective model of the base image, and \(K=\mathbb C(B)\).

Any two abscissae generate \(K\). For two rows \(x=R_i,\ x'=R_k\) use \(t=(x'-x)/(k-i)\), \(r=x-it\); for two columns use transposition \([r:t:z]\mapsto[r:z:t]\). For a cross pair \(x=R_i,\ y=C_j\),
\[
t=(x+j)/(y+i),\qquad r=(xy-ij)/(y+i).
\]
Here \(y+i=L_{ij}/t\) is nonzero at the admissible point. In projective plane coordinates this recovery is
\[
[L_{ij}:t:z]=[(x+j)(y+i):x+j:y+i].
\]
The homogeneous first coordinate on the left is \(r+it+jz\).

Suppose the elliptic points \(P,Q\) of a pair satisfy a constant relation. As in [SixAxisConics](SixAxisConics.md#dependent-pairs), the Gaussian Bézout identity yields its image as the elliptic coset
\[
D=\{([a]s+p,[b]s+q):s\in E\},
\qquad (a,b)=1,\quad ab\ne0.
\]
The parameterization is an isomorphism onto \(D\): a Bézout combination of the two centered coordinates recovers \(s\). The primitive relation is \([b]P-[a]Q=U:=[b]p-[a]q\). Dividing any common factor in an initial relation is legitimate because a morphism to a finite kernel is constant. The primitive constant is the one used below.

The independent sign group of \(E^2\to(\mathbb P^1)^2\) describes the degree of \(D\to B\). Away from finitely many intersections of distinct sign translates, the fibers on \(D\) are the orbits of its stabilizer under this group. A single sign change cannot stabilize \(D\), since it negates just one nonzero entry of its tangent direction. Simultaneous negation stabilizes \(D\) precisely if \(2U=0\). This gives two distinct cases.

- If \(U\notin E[2]\), the map \(D\to B\) has degree one. Thus \(B\simeq E\), of genus one and \(j=1728\), and both ordinates already belong to \(K\). These are trivial characters, and their elliptic lifts live on the base itself.
- If \(U\in E[2]\), simultaneous negation acts on the \(s\)-curve as \(s\mapsto -s+v\) for some \(v\in E\). Shift the origin to a solution of \(2s=v\). Then \(B=E/\{\pm1\}\simeq\mathbb P^1\), both \(p,q\) in the new parameterization belong to \(E[2]\), and both ordinates generate \(\mathbb C(E)\) over \(K\). Their common character is nontrivial. Each abscissa on \(B\) is a Lattès map with degree \(N(a)\) or \(N(b)\), by the degree square with two vertical maps of degree two.

In particular genus one is realized even through a rational admissible point with a nontorsion translate. Take \(r=5,t=3\), with cells \(1,\ldots,9\), and the row pair \(x=2,x'=5\). Set \(P_0=(2,\sqrt6),Q_0=(5,2\sqrt{30})\), and take the coset \(Q=P+Q_0-P_0\). The translate \(Q_0-P_0\) is nontorsion: there is a Galois automorphism fixing \(P_0\) and negating \(Q_0\). Torsion of the translate would then make \(2Q_0\) torsion, contrary to the fact that the rational torsion of its congruent-number twist is just its two-torsion. This fact is also used in [CubeTransfer](CubeTransfer.md#theorem-a-rank-at-most-one). The other four coordinates lift over a finite extension and all ordinates are nonzero at the displayed point.

## A block containing a pair contains exactly two coordinates

On the function field of any lifted component, the sign characters of its six ordinates split every constant relation into constant relations within the individual character blocks. This follows by applying the character projectors to the invariant differentials as in [SixAxisLines](SixAxisLines.md). In particular a pair relation with both coefficients nonzero must be in one block. The common field of the ordinates of that block is \(K\) in genus one and the shared quadratic function field in genus zero, so it is the function field of \(E\) in either case. Every additional map in the block would therefore be a nonconstant affine elliptic map \(E\to E\).

Three coordinates of one axis are impossible on this common elliptic source. In the notation of [CubeTransfer](CubeTransfer.md#classification-of-cosets-on-s), they satisfy the abscissa progression and all three are nonconstant. For clarity, write their abscissae as \(\wp(as+p),\wp(bs+q),\wp(cs+u)\). At a middle pole at least one endpoint has a pole. One alone would force a Gaussian rational square to be \(2\) or \(1/2\), which is impossible. Thus all three have a shared pole, where the three double-pole coefficients balance. At any extra endpoint pole both endpoints would have to cancel, forcing \(a^2=-c^2\), inconsistent with the balance at the middle pole. The three pole sets are therefore equal. Their kernels are equal, so the three multipliers are associates. The balance of squared units forces all three squared multipliers equal. Equal squared multipliers and a shared pole give identical abscissae, contradicting distinctness.

For a mixed triple, transpose if needed and write \(x=R_i,x'=R_k,y=C_j\). Then
\[
(x'-x)/(k-i)=t=(x+j)/(y+i).
\]
On the common elliptic parameter curve, \(x+j\) and \(y+i\) have everywhere even divisor orders. This is the pullback of \(X-e\) for a finite two-torsion abscissa \(e\), with divisor \(2(e,0)-2O\). Thus every zero of \(x'-x\) has even multiplicity.

Here is the consequence for two distinct elliptic abscissae \(x=X([a]s+p),x'=X([b]s+q)\), with \(a,b\ne0\) and arbitrary translates. A finite equality of the abscissae comes from \(P=\pm Q\), where \(P=[a]s+p,Q=[b]s+q\). If the common elliptic point is outside \(E[2]\), the zero of the difference is simple. Indeed the derivative of \(X\) upstairs is nonzero there, and the difference of the tangent slopes is proportional to \(a-b\) or \(a+b\). If the corresponding slope were zero, the equality at one point would give \(P=Q\) or \(P=-Q\) identically. At a finite two-torsion equality, \(X\) has a quadratic local expansion and the difference vanishes to order two. A cancellation of the quadratic term would require \(a^2=b^2\), again making the abscissae identical. At a shared pole both maps take value \(O\).

Consequently even zeros imply that every solution of either \(P=Q\) or \(P=-Q\) is at common two-torsion, including shared poles. The cases \(a=b\) and \(a=-b\) are impossible: the equation with nonconstant left-hand side is surjective, and any solution at common two-torsion would also solve the constant equation, giving identical abscissae. The two sets of solutions are now equal nonempty cosets of \(\ker[a-b]\) and \(\ker[a+b]\). Equality gives the same kernel and hence associated Gaussian multipliers. With \(a,b\ne0\), the only possibilities are \(b=\pm ia\). At any simultaneous solution \(P=Q\in E[2]\), so \(Q=[\pm i]P+T\) with \(T\in(1-[\pm i])E[2]=\{O,(0,0)\}\). The abscissa \(x'\) is then \(-x\) or \(1/x\), both excluded at \(x,x'>1\). This handles mixed triples.

The argument applies without any involution assumption on the genus-one base. It proves that the pair exhausts its block, and on a genus-one base there cannot be a second pair since all pair characters there are trivial.

## Local degree facts on a rational base

Assume \(B\simeq\mathbb P^1\). For any pair in a relation, use its own \(E\to B\) with \(p,q\in E[2]\) and \((a,b)=1\). If both images at \(s\) belong to \(E[2]\), then \(s\in E[2]\) by Bézout applied to \(2s\). For any specified values of both images there is at most one \(s\), since the common kernel is zero. Consequently simultaneous branch-value conditions for its two abscissae occur at at most one base point for each prescribed pair of values and have simple orders there. Individual branch-value orders on \(B\) are two outside the branch set \(S\) of \(E\to B\) and one on \(S\). The branch values on the target of an abscissa are \(0,\pm1,\infty\).

For a pair of rows in a relation the difference is a nonzero constant times \(t\). On its elliptic parameter curve, every pole of either abscissa is a double pole of their difference. At a shared pole cancellation would need \(a^2=b^2\), which would imply equal abscissae as before. Finite zeros are simple or double by the local comparison above, and double ones occur only at common two-torsion and hence on the branch of \(E\to B\). Every zero of \(t\) on \(B\) is therefore simple. If \(t\) also has only simple poles, all poles of both rows lie in \(S\), so \(\ker[a],\ker[b]\subseteq E[2]\). In that event \(a,b\mid 2\) in \(\mathbb Z[i]\), and at least one of the two is a unit. The same statements hold for a column pair with \(t\) replaced by \(1/t\).

If two distinct coordinates on \(B\) both have degree one, the plane base degree is at most two. This follows directly by substituting two Möbius functions into the recovery formulas and clearing denominators with binary forms of degree two. With such a base degree the established [line](SixAxisLines.md) and [conic](SixAxisConics.md) results already preclude two independent relations.

## Two pair relations in different blocks

The pairs are disjoint, since each coordinate has just one character. Up to transposition the possibilities are two pure pairs on opposite axes, a pure pair and a mixed pair, or two mixed pairs.

**Rows and columns.** The row pair gives simple zeros of \(t\) and the column pair gives simple zeros of \(1/t\). Hence \(t\) has only simple zeros and poles. Each pair then has a unit multiplier by the local degree facts. These two degree-one projections give plane degree at most two.

**Rows and a mixed pair.** The row pair gives simple zeros of \(t\). For the mixed pair write \(x=R_i,y=C_j\) with \(t=(x+j)/(y+i)\). Outside the branch of its own double cover, neither a zero of \(x+j\) nor a pole of \(y+i\) can be canceled, since cancellation would require both elliptic images to be two-torsion. Either condition would give a double zero of \(t\). Thus the points of the elliptic source giving \(x=-j\) or \(y=\infty\) all lie in \(E[2]\). It follows that both multipliers divide \(2\), with one a unit.

If the other multiplier has norm two, one elliptic map differs from \([u(1+i)]\) of the other by a two-torsion translation, with \(u\) a unit. This is excluded at the real admissible point by the same calculation as for conics: \(X([1+i]P)=-i(X-1/X)/2\) is nonzero and purely imaginary when \(X>1\), and a real invertible fractional-linear translation preserves nonreal abscissae. If the multiplier has norm four it is associated to \(2\). If it occurs on the row, \(x+j\) has a simple zero at every point of \(S\), and the column of unit multiplier has a simple pole at one of these points. If it occurs on the column instead, \(y+i\) has a simple pole at every point of \(S\), and the unit row has a simple zero of \(x+j\) at one of them. In either case \(t\) has a double zero. Hence both multipliers are units, giving plane degree at most two.

**Two mixed pairs.** Write the pairs as \((R_i,C_j),(R_k,C_\ell)\) with \(i\ne k,j\ne\ell\). Write their projection degrees as \(u_i,v_j,u_k,v_\ell\), respectively, and the plane degree as \(d\). For the first pair express \(x+j=A/B_0\), \(y+i=C/D_0\) in coprime binary forms of degrees \(u_i,v_j\), respectively. Recovery in the plane uses
\[
[L_{ij}:t:z]=[AC:AD_0:B_0C].
\]
The common factor occurs exactly at simultaneous zeros \(x=-j,y=-i\). There is at most one by the local degree facts and both zeros are simple. Recovery is birational, so \(d=u_i+v_j-\epsilon_A\) with \(\epsilon_A\) equal to zero or one. Likewise \(d=u_k+v_\ell-\epsilon_B\).

The two rows recover the plane by an affine linear coordinate change on \((R_i,R_k)\). Clearing their denominators gives \(d=u_i+u_k-H_R\), where \(H_R\) is the degree of the common part of their pole divisors, using the minimum order at each point. Transposition gives \(d=v_j+v_\ell-H_C\). Addition yields
\[
H_R+H_C=\epsilon_A+\epsilon_B.
\]

For each pole of the first row \(x=R_i\), write \(R_k=x+(k-i)(x+j)/(y+i)\), where \(y=C_j\). If \(y+i\) has a zero or pole, the pole of \(R_k\) has order at least that of \(x\). If \(y+i\) is a nonzero finite value, the leading term can cancel only when \(y=-k\). Simultaneous \(x=\infty,y=-k\) is a prescribed pair of branch values and contributes a loss of at most one simple pole. Therefore \(H_R\ge u_i-1\). By the same argument with \(C_\ell=y+(\ell-j)(y+i)/(x+j)\), its only possible loss is at \(y=\infty,x=-\ell\), and \(H_C\ge v_j-1\). We obtain
\[
d\le 2+\epsilon_B
\]
and, using the second pair, \(d\le2+\epsilon_A\). If \(d=3\), both epsilons are one, and the sum of the two Gaussian norms in each pair is four. The positive possibilities \((1,3),(3,1)\) fail because three is not a sum of two integer squares, and \((2,2)\) fails because both multipliers would be divisible by \(1+i\). This also gives \(d\le2\).

All configurations reduce to the line or conic theorem. In particular a second constant relation independent of a unique pair could only use a different block with at least three nonzero coefficients. That block cannot have genus one, since maps from an elliptic curve to \(E\) are pairwise dependent up to translation. This proves the claimed restriction on remaining anomalies.

## Reality and rationality of the genus-zero pair

The origin shift expresses the pair using Gaussian multiplication and the rational \(E[2]\), so the base is parameterized over \(\mathbb Q(i)\) by the source abscissa \(X(s)\). If both target abscissae are real \(>1\) at the point, both elliptic images are real. Conjugating the two equations with the same \(p,q\in E[2]\) and eliminating \(\bar s\) gives \([a\bar b-b\bar a]s=0\). Thus if \(a/b\) is nonreal, both elliptic images are torsion.

If the two target abscissae are rational \(>1\), such torsion is impossible by rational torsion on the congruent-number twists. Hence \(a/b\in\mathbb Q\). Coprimality over the Gaussian integers then makes \(a,b\) a common unit times coprime ordinary integers: write \(a/b=m/n\) in lowest terms, use integral Bézout coefficients to factor out the same Gaussian number, and use Gaussian coprimality to see that this number is a unit. Changing the source parameter by this unit gives a parameterization over \(\mathbb Q\). At the rational point, the two ordinate square classes coincide over \(\mathbb Q\), since changing just one sign in the primitive relation with rational two-torsion constant would make a nonzero multiple of one point torsion. The source abscissa at this point is rational as well, by recovering \(s\) by the integral Bézout combination after subtracting the rational translates. This rationality argument uses the two-torsion translates specific to the genus-zero case. The genus-one example above has a nontorsion translate.

## Verification scope

[SixAxisPair.lean](../lean/MagicSquareResearch/SixAxisPair.lean) checks `row_recovery`, `mixed_recovery`, and the vanishing criterion for the leading cross coefficient. Given the geometric degree and pole-deficit identities, `two_mixed_coprime_plane_degree_le_two` proves the degree bound using the Gaussian norm obstruction. `coprime_common_kernel`, `unit_associate_sum_difference`, `cm_abscissae_excluded`, `real_images_scalar_elimination`, and `rational_slope_common_factor` verify the algebraic parts of the branch, sign, and rationality arguments. The quotient, local orders, isogenies, and geometric hypotheses of the algebraic checks are proved in writing. [Lean audit](../evidence/logs/SixAxisPair.log)

