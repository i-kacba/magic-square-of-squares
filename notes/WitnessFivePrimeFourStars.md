# Five split primes with all four directions balanced once

Write the centre root as \(e=pqrst\). The independent Gaussian rows \(P,Q,R,S,T\) have those five distinct split prime norms. The four physical columns are \(a,b,c=a+b,d=a-b\), with projection signs \((+,+,+,-)\). Each of the first four rows has its balanced index in its own column in that order. The fifth row has no balanced index. The earlier five-prime grouped, one-star, two-star and three-star records have different balanced-index counts or a grouped row. Both invariants survive the layout symmetries.

| Row | \(a\) | \(b\) | \(c\) | \(d\) |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | balanced | + | + | − |
| \(Q\) | + | balanced | + | + |
| \(R\) | + | − | balanced | − |
| \(S\) | + | + | + | balanced |
| \(T\) | + | + | + | + |

This final orientation has five distinct signatures modulo row conjugation and determinant \(1\) on the four rows after subtracting the \(T\) row. No full witness was recovered.

## The strict-inequality test

In the split component modulo the balanced prime square, only one of the two terms in each unbalanced projection survives. If row \(i\) is balanced, compare columns \(j,k\) with unit coefficients in the physical equations. The two corner rows give two comparisons each. At either edge there is one unit-coefficient comparison. For row signs \(m_{ij}\), let
\[
 e_\ell=\left|m_{ij}m_{\ell j}-m_{ik}m_{\ell k}\right|
 \qquad(\ell\ne i).
\]
The comparison makes the real or imaginary coordinate of the square of a mixed Gaussian word divisible by \(p_i^2\). The exponents in the mixed word are \(e_\ell\), with conjugation chosen by the signed difference. Distinct odd prime norms give a primitive mixed word. Both coordinates of its square are nonzero and strictly smaller in absolute value than its norm. Hence \(p_i^2<\prod_{\ell\ne i}p_\ell^{e_\ell}\).

Normalize each row by making its first extreme sign positive. The program checks all \(4^4\cdot8=2048\) orientations in this fixed physical order. The only inequalities tight at equal positive logarithms are those with exponent sum two. Iteratively remove a row when each of its tight comparisons uses a target outside the remaining set. A nonempty fixed set is impossible by taking its maximum logarithm. If all rows are removed, assign rank zero to \(T\) and use the removal round for every other row. A small perturbation of equal logarithms in the direction \(3^{-\mathrm{rank}}\) makes each tight comparison strict because one target was removed earlier. Every previously strict inequality remains strict. There are 136 blocked and 1912 feasible sign profiles for these inequalities. This census uses the magnitudes of the comparison terms, so the projection signs do not change the count.

With all extreme signs positive the three comparisons on \(a,b,c\) force \(p^2<qr,\ q^2<pr,\ r^2<pq\). Lean derives the divisibilities from the original Gaussian words and proves the contradiction.

## Two stronger global exclusions

For the variants below write \(X,Y,Z,U\) for the phase ratios \((P^+/P^-)^2,(Q^+/Q^-)^2,(R^+/R^-)^2,(S^+/S^-)^2\), respectively, in the chosen component. Write \(W=(T^+/T^-)^4\). The balanced block has its plus evaluation killed to second order. The other evaluations in these ratios are units.

In both variants and the final orientation, the other three columns at the balanced \(s\) edge are \((-X,-YZ^2,-Z)\) up to a common unit. The equations give \(X=YZ^2\) and \(Z=2X\). Therefore \(4XY=1\) modulo \(s^2\). With \(A=PQ=u+iv\) this says \((2A-\bar A)(2A+\bar A)=0\) in the component. The factors differ by a unit, so one is a unit modulo \(s^2\) and the other vanishes. The norm of the vanishing Gaussian integer is divisible by \(s^2\). The two norms are \(u^2+9v^2\) and \(9u^2+v^2\). Thus \(s^2\le9pq\).

1. Flip \(R\) at \(b\) only. At \(p\) the surviving tuple is \((0,-YZ^2,-Z,U)\), giving \(YZ=1\) and \(U=Z\). This forces \(p^2\mid\Im((QS)^2)\). At \(q\) the tuple is \((-X,0,-Z,U)\), with \(U=-X\), so \(q^2\mid\Re((S\bar P)^2)\). The coordinate products \(2xy\) and \((x-y)(x+y)\) respectively force \(p^4\le qs\) and \(q^4\le2ps\). Coprime opposite-parity coordinates ensure that an odd prime dividing a product to order two divides one factor to order two. The factors are nonzero. These bounds imply \((pq)^2\le18\). Lean checks the contradiction also with the weaker edge norm bound \(s^2\le25(pq)^2\) and \(pq>50\).
2. Flip \(R\) at \(b\) and \(P\) at \(d\). At \(p\), \(YZ=1\) still gives \(p^4\le qr\). At \(q\), \(XU=-1\) gives \(q^4\le2ps\). At \(r\), the offsets at \(a,d\) are \(-X,X^2U\), so \(d=2a\) forces \(XU=-2\). Taking the norm of \((PS)^2+2\overline{(PS)^2}\) gives \(r\le3ps\). Hence \(p^3\le3qs,\ p^5\le81q^3,\ q^7\le36p^3\). Combining the last two gives \(q^{26}\le36^5\,81^3<5^{26}\). Lean checks the arithmetic from these four norm inequalities. 

## Constructing the final orientation

Also flip \(R\) at \(d\), as in the table. At \(p\) the \(b,c\) comparison gives \(YZ=1\), or \(p^2\mid\Im((QR)^2)\). At \(q\) the leading tuple is \((-X,0,-Z,X^2 Z^2 U)\), giving \(Z=X\) and \(X^3U=-1\). The first of these is \(q^2\mid\Im((R\bar P)^2)\). At \(r\) the leading tuple is
\[
 (-X,\ X^2 Y U^2 W,\ 0,\ -Y^2 U W).
\]
The two equations give \(2X^2U=Y\), \(W=4(X/Y)^3\). The first implies that \(2\) is a square modulo \(r\), hence \(r\equiv1\bmod8\). The two edge equalities in these normalized coordinates are checked in Lean. In this orientation \(r\) is bounded by \(3p^2qs\) from the norm of \(2(P^2 S\bar Q)^2-\overline{(P^2 S\bar Q)^2}\). The earlier contradiction using \(r\le3ps\) does not follow.

Choose oriented \(Q,S\) first. Solve \(X^3U=-1\) at \(q^2\) by lifting each root of \(Uk^6=-1\bmod q\), where \(k=P^+/P^-\). Each lift is one homogeneous linear congruence on the two coordinates of \(P\). The other line for \(P\) is \(2PQ=\pm\overline{PQ}\) in the \(s^2\) component. Once \(P\) is fixed, obtain three independent line constraints on \(R\) from the two corner conditions and \(Z=2X\) at \(s^2\). The last constraint uses both lifts of \(\sqrt{2}\bmod s^2\) for the ratio of \(R\bar P\). The pair and triple intersections use exact lattice bases of determinants \(q^2s^2\) and \(p^2q^2s^2\). Each step verifies the determinant and checks both basis vectors in all the equations. Every two-dimensional lattice is Gauss reduced before generating the specified coefficient box.

## Exact elimination and computation

Remove \(T^4\) and put \(z=S^4,\ K=s^2\). The four signed complex words are
\[
 Az,\quad Bz,\quad Cz,\quad KD,\qquad
 A=p^2Q^4R^4,\ B=q^2P^4\bar R^4,\ C=r^2P^4Q^4,\ D=-\bar P^4Q^4\bar R^4 .
\]
Use \(F=C-A-B,\ J=B-A\). Both equations hold precisely when the projections of \(T^4 zF\) and \(T^4(KD+zJ)\) have zero imaginary part. Since \(F\) has odd real part, the direction of \(T^4\) is the conjugate of \(zF\). Taking the determinant of the errors gives
\[
 u\Re z+v\Im z=kK,\quad
 u=\operatorname{area}(F,D),\quad v=\operatorname{area}(iF,D),\quad
 k=-\operatorname{area}(F,J),
\]
where \(\operatorname{area}(A,B)=\Re A\Im B-\Im A\Re B\). The norm equation \(|z|^2=K^2\) reduces recovery to two points on a circle. The discriminant \(u^2+v^2-k^2\) must be an integer square. For each square discriminant the program tests both rational points, verifies both Gaussian fourth-power lifts, checks the original signs and offsets, and checks all nine squares and eight sums. Lean proves the line equation and the square discriminant condition from the signed physical alignment.

The first replay uses \(Q=2\pm i,3\pm2i,5\pm2i\), \(S=4\pm i,5\pm4i\), and every basis coefficient in \([-2,2]\) at each of the two lattice stages. It checks 146 primitive \(P\) directions, accepts 48 prime norms for \(P\), and checks 866 primitive \(R\) directions with multiplicity across the different first choices. Fifty triples pass the construction lines, \(r\equiv1\bmod8\) and the SymPy primality predicate. For norms above 64 bits this predicate can retain a probable prime, which only enlarges the tested set. The exact discriminant of every triple is positive and nonsquare. None passes the independent check at \(r\) for the corresponding fixed \(S\).

For \(P=59+20i,\ Q=2+i,\ R=6041888-2978385i\), both real circle points give positive distinct entries. The exact test reduces the real parts, the offsets and their pairwise sums and differences modulo the quadratic defining the real points. The resulting polynomials have no zero at either point. The discriminant is a nonsquare modulo 19. Lean certifies the exclusion for this fixed triple with arbitrary nonzero \(S,T\).

## Complete fixed-\(q\) range

The \(r\) condition gives \(r\le3p^2qs\), and the corner line gives \(p^4\le qr\). Together they give \(p^2\le3q^2s\). Combining with \(s^2\le9pq\) gives \(s^3\le243q^4\). Thus fixing \(Q\) bounds both \(S\) and \(P\) without placing coordinate limits on \(R,T\). The finite replay starts from all oriented prime \(S\) in the resulting norm range and uses \(s\equiv1\bmod8\) from \(Z=2X\). It enumerates all prime \(P\) under \(p^2\le3q^2s\), tests the edge and corner lines, then factors the norm of \(2(P^2 S\bar Q)^2-\overline{(P^2 S\bar Q)^2}\) to recover every possible \(R\). Any such \(R\) must have prime norm occurring at least to the second power. The last circle calculation has arbitrary free block sizes. The scope covers only this signed orientation.

For \(q=5,13,29\) the upper bounds on \(s\) are 53, 190, 555. Per orientation of \(Q\), the program covers respectively 4, 14 and 42 oriented \(S\). After checking the existence of the corner slope and the norm bounds it tests respectively 12, 92 and 2720 oriented \((P,S)\) pairs. None passes both line conditions. This excludes all heights in this orientation for both generators above each of those three primes. Enumeration and primality filtering are program results. The norm bounds and the algebraic circle obstruction are checked in Lean.

The coefficient limits in the first replay describe vectors in specified Gauss-reduced bases. The second replay uses necessary norm bounds and does not rely on those coefficient limits.

The reconstruction control uses \(B=3+2i\), \(P=S=B,\ Q=B^3,\ R=\bar B^3,\ T=\bar B\). Both fourth powers are recovered, and all eight sums equal \(3\cdot13^{18}\). The nine entries are positive squares with three distinct root values. The control checks the new signed layout and uses overlapping prime support. Its normalized roots are \(28321,28561,28799\).

~~~sh
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFourStars.py 2 2
env PYTHONDONTWRITEBYTECODE=1 python3 WitnessFivePrimeFourStars.py bounded
lake build +MagicSquareResearch.WitnessFivePrimeFourStars
~~~
