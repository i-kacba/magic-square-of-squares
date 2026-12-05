# Excluding anomalous curves with a two-coordinate relation

Use \(E:Y^2=X^3-X\), \(I=\{-1,0,1\}\), \(R_i=r+it\), \(C_j=(r+j)/t\), and \(L_{ij}=r+it+j\) on the two-axis surface \(T\subset E^6\) in [CubeTransfer](CubeTransfer.md). The base point is real admissible when \(t\ne0\) and its nine \(L_{ij}\) are nonzero, distinct and of one strict sign. Normalize the axes as in [SixAxisConics](SixAxisConics.md) so that \(t>0,\ r>1+t\) at the point. In particular all six abscissae are \(>1\) there.

**Theorem.** An irreducible curve in \(T\) through an admissible lift that has a nonzero constant elliptic relation supported on at most two coordinates lies in no coset of codimension at least two in \(E^6\). This holds for every plane degree of the base image and also for complex curves through the real point.

A curve in the open chart cannot have a constant base image, by finiteness over \((r,t)\). A single-coordinate relation makes that coordinate constant because nonzero elliptic endomorphisms are finite. A constant coordinate puts the base image in a line, where [SixAxisLines](SixAxisLines.md) gives the result. Henceforth all coordinate maps are nonconstant. By [SixAxisPair](SixAxisPair.md), a two-coordinate relation exhausts its character block and there is at most one independent relation supported on pairs. Any additional relation would therefore use at least three coordinates in a different character block. This follows by the sign-character projectors for pulled-back invariant differentials. We prove that none of the remaining blocks can have three members.

Let \(B\) be the smooth projective model of the base. The points \(P,Q\) of the pair parameterize an elliptic coset
\[
P=[a]s+p,\qquad Q=[b]s+q,\qquad (a,b)=1,\quad ab\ne0,\qquad
[b]P-[a]Q=U.
\]
Write \(H=E\) for the \(s\)-curve. Its map to \(B\) is an isomorphism if \(U\notin E[2]\), and the quotient by \(s\mapsto-s\) after shifting the origin if \(U\in E[2]\). In the latter case the pair translates \(p,q\) belong to \(E[2]\). These facts apply before any ramification calculations, including when both pair ordinates already lie in \(\mathbb C(B)\).

For a nonzero meromorphic function on a smooth curve, its *odd support* is the set of points of odd divisor order. Equal square classes over \(\mathbb C(B)\) have equal odd supports after pullback to \(H\). On \(H\), each paired abscissa \(x=X(P)\) or \(y=X(Q)\) has double poles with even local Laurent expansion. At a finite value in \(I\) its shifted function vanishes to order two and has even local expansion. Indeed a nonconstant affine elliptic map is unramified and the involution of the abscissa is negation about any two-torsion point.

## A pair on one axis

Transpose if necessary and let \(x=R_i,\ x'=R_k\) be the pair, with \(w\) the third row. On \(H\), \(t=(x'-x)/(k-i)\) has an ordinary simple zero: if every zero were even, the proof for mixed triples in [SixAxisPair](SixAxisPair.md#a-block-containing-a-pair-contains-exactly-two-coordinates) would give \(x'=-x\) or \(x'=1/x\), inconsistent with the admissible point. A zero of odd order here is a simple equality \(x=x'\) outside \(I\cup\{\infty\}\), by the same local elliptic calculation. At this zero one has \(w=r=x\). Thus the row radicand \(f(w)=w^3-w\) is a unit, and every column radicand \(f(C_j)\) has a pole of order three. The third row is separated from all columns, even after pullback to \(H\).

The only possible extra block with at least three members is therefore the three columns. For each column its odd support on \(H\) is the parity of
\[
\operatorname{div}(w+j)+\operatorname{div}(t),
\]
since \(f(C_j)=t^{-3}(x+j)(x'+j)(w+j)\) and the paired shifted factors have even divisors. Equal parities for the three columns force every zero of every \(w+j\) to be even, because the three zero sets are disjoint. The poles of \(w\) are even as well. It is an affine linear combination of \(x,x'\), whose only principal parts are double poles with zero simple coefficient. Thus \(\operatorname{div}(f(w))\) is even on \(H\).

Adjoining the ordinate \(\sqrt{f(w)}\) to \(\mathbb C(H)\) gives either the same field or an unramified quadratic extension. In both cases the smooth projective source is elliptic. All three rows now define maps from that source to \(E\). Precomposing with an isogeny from \(E\) to this source, available by duality if the unramified extension is nontrivial, gives three affine elliptic maps from \(E\) to \(E\) with the same abscissa progression. This contradicts the three-row pole calculation in [SixAxisPair](SixAxisPair.md#a-block-containing-a-pair-contains-exactly-two-coordinates). This excludes the extra block for either pure-axis pair.

## A mixed pair and its residual rectangle

Take \(x=R_i,\ y=C_j\). Write \(k<\ell\) for the other two row indices and \(u<v\) for the other two column indices. For \(h\in\{k,\ell\}\), \(e\in\{u,v\}\), put
\[
N_{he}=(x+e)(y+h)-(h-i)(e-j).
\]
Since \(t=(x+j)/(y+i)\), one has \((y+i)L_{he}=N_{he}\). The factor \(y+i\) has an even divisor on \(H\). The omitted cells in the mixed pair's row and column also have even divisors on \(H\): \(L_{ie}=x+e\) and \(L_{hj}=t(y+h)\), with \(t\) a quotient of two functions of even divisor.

At each point of \(H\), let \(A,B,C,D\) denote the divisor orders of \(N_{ku},N_{kv},N_{\ell u},N_{\ell v}\) modulo two. The four remaining radicands have parities
\[
 A+B,\qquad C+D,\qquad A+C,\qquad B+D.
\]
The column denominators \(t^3\) have even divisor. The four parities sum to zero. If any three coordinates have one character over the base, their pullback parities agree, so all four agree. Equality of the four sums gives \(A=D\) and \(B=C\) at every point. Thus the opposite numerators on each of the two diagonals of the rectangle have the same odd support. This statement concerns pullback parity on \(H\).

### Where a diagonal can contribute an odd point

A numerator has only even poles. If \(x\) or \(y\) has a pole, the product \((x+e)(y+h)\) has a pole of order two or four unless the other factor vanishes. In that cancellation case both paired maps take two-torsion values, so both expansions are even in a local parameter and \(N_{he}\) has even order again. Hence an odd point of a numerator is a zero at finite \(x,y\).

At \(y=-i\) the numerator is \((h-i)(x+j)\), so a zero requires \(x=-j\) and both expansions are even. At \(x=-j\) with \(y+i\ne0\) the numerator is \((e-j)(y+i)\ne0\). Therefore a common odd zero for two opposite numerators is at finite \(r,t\) with \(t\ne0\), on both corresponding cell lines. Write \(p_0=v-u>0,\ q_0=\ell-k>0\). On the first diagonal \(L_{ku}=L_{\ell v}=0\) gives \(t=-p_0/q_0\); on the second \(L_{kv}=L_{\ell u}=0\) gives \(t=p_0/q_0\). Recovering \(r\) from \(L_{ke}=0\) gives
\[
x=(i-k)t-e,\qquad y=-k+(j-e)/t
\]
with \(e=u\) for the first diagonal and \(e=v\) for the second. The resulting pairs \((x,y)\) are as follows.

| \((i,j)\) | First diagonal | Second diagonal |
| --- | --- | --- |
| \((-1,-1)\) | \((1,1)\) | \((-2,-2)\) |
| \((-1,0)\) | \((3,-1/2)\) | \((-3,-1/2)\) |
| \((-1,1)\) | \((2,-2)\) | \((-1,1)\) |
| \((0,-1)\) | \((-1/2,3)\) | \((-1/2,-3)\) |
| \((0,0)\) | \((0,0)\) | \((0,0)\) |
| \((0,1)\) | \((1/2,-3)\) | \((1/2,3)\) |
| \((1,-1)\) | \((-2,2)\) | \((1,-1)\) |
| \((1,0)\) | \((-3,1/2)\) | \((3,1/2)\) |
| \((1,1)\) | \((-1,-1)\) | \((2,2)\) |

When both values belong to \(I\), both local expansions are even and the diagonal cannot contribute. At the six other abscissae \(\pm2,\pm3,\pm1/2\), the elliptic points are nontorsion. One classical verification uses Lutz–Nagell. For each abscissa \(z\) choose a signed \(d\in\{6,-6\}\) such that \(f(z)/d\) is a rational square. Passing to the twist \(E_d:y^2=x^3-d^2x\) makes the point rational with abscissa \(dz\). The abscissa of its double is \(d(z^2+1)^2/(4z(z^2-1))=25/4\). Rational torsion on the integral model \(E_d\) has integral abscissa, so the point has infinite order.

### The genus of the putative extra block

Fix one of the displayed pairs of nontorsion abscissae. Two lifts to the coset differ only by signs on the elliptic coordinates. They cannot differ by a single sign, since subtraction from the primitive relation would give a nonzero endomorphism killing one of the nontorsion points. The signs together with the two coordinate values determine at most one parameter since the multipliers are coprime. Thus the lifts are at most a simultaneous-sign pair.

If \(B\) has genus one, simultaneous negation would change \(U\) to \(-U\ne U\). There is at most one lift per diagonal. Each numerator has even total number of odd zeros since its poles are even and its divisor has degree zero. Each diagonal odd support is therefore empty. The potential residual character would define an unramified quadratic cover of \(B\), again of genus one. A nontrivial block with at least three maps on that elliptic source would give a dependent pair by the isogeny and its dual, contradicting [SixAxisPair](SixAxisPair.md).

If \(B\simeq\mathbb P^1\), simultaneous signs give at most one point of \(B\) for each of the two diagonal candidates. The central and corner index choices in the table have at least one diagonal with both values in \(I\). For an edge index choice the two candidates have one fixed abscissa, \(\pm1/2\), and the other changes from \(3\) to \(-3\) or conversely. The two candidates cannot both belong to the pair image. If they did, use simultaneous negation to match the elliptic point of the fixed abscissa in both lifts. The other point would change from \(Q\) to \([\pm i]Q\) (or the same argument with the roles swapped). Subtracting the primitive relations gives \([a(\pm i-1)]Q=0\). This contradicts the nontorsion of the point with abscissa \(3\) or \(-3\).

Hence there is at most one base point from the two diagonal candidates contributing an odd order outside the branch set \(S\) of \(H\to B\). This set \(S\) has four points. Outside \(S\), pullback preserves the parity of the valuation. The putative common residual square class therefore has odd support of size at most five on \(B\), and even cardinality by degree zero. It has at most four branch points. Its double cover has genus at most one. A genus-zero source admits no nonconstant elliptic map, and a genus-one source with two nonconstant maps to \(E\) supplies a dependent pair. Both conclusions exclude the residual block.

## Consequence for cosets and the boundary

Every extra block of size at least three has been excluded. By the pair theorem and the character separation, the constant relation module has rank at most one. A coset in \(E^6\) of codimension at least two supplies two independent constant relations as in [SixAxisLines](SixAxisLines.md). Coordinate maps extend to the smooth projective model by properness of \(E\). A relation on a closure holds on the dense open used in the proof, and a curve supported in the boundary has no admissible lift. The constant-coordinate cases were covered by the line theorem.

Any remaining anomalous curve through an admissible point must have all nonzero constant relations supported on at least three coordinates. The result concerns elliptic cosets and leaves full-square existence open.

## Verification scope

[SixAxisPairResidual.lean](../lean/MagicSquareResearch/SixAxisPairResidual.lean) checks the residual numerator and boundary identities, the opposite-cell recovery and the full intersection table, the exact twisted duplication values used with Lutz–Nagell, the parity of the four residual radicands, and the algebraic sign and branch-number obstructions. Local expansions, the orders of odd supports under pullback, the geometric arguments on elliptic maps and covers, Lutz–Nagell, and the final implication for cosets are written. [Lean audit](../evidence/logs/SixAxisPairResidual.log)

