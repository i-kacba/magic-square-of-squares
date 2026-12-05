# Signed 1112 at three squared prime factors, all-half rows

This concerns `MagicSquares.exists_magic_square_squares` at a primitive center root $e=p^2q^2r^2$, for three distinct primes and all three rows of half-heavy type. The light tags are the three different directions supplied by `AllDepthTripleLight.all_half_three_tags`. The Lean interface assumes exactly three prime factors, each of depth two.

Let $P,Q,R$ be the Gaussian generators conjugated by the row orientations and labeled by their minority light tags. After the column conjugations the words for the lights and the heavy direction are
$$
 L_P=(\bar P Q R)^4,\qquad L_Q=(P\bar Q R)^4,\qquad
 L_R=(P Q\bar R)^4,\qquad H=pqr(P Q R)^2.
$$
An integer offset is $\operatorname{Im}(W^2)$. The fit retains the independent signs for $(a,b,a+b,a-b)$. Gaussian units contribute signs to the squared words, and whole-word conjugation negates the offset. [Actual words and tag selection](../lean/MagicSquareResearch/TripleLightSixAllHalfWords.lean)

## Paired projections and heavy-corner exclusion

At $p^2$ take the split component $f_p$ with $f_p(P)^2=0$ and $f_p(\bar P)$ a unit. The heavy offset vanishes. For the two light tags at $P,Q$, the board supplies weights $d,c$, respectively. A light weight is one at a corner or when the heavy direction is a corner. It is two at the other edge when the heavy direction is an edge. Both comparisons use the same sign $s=\pm1$ fixed by the integer offsets and the board.
$$
 c f_p(R^8)=-s d f_p(\bar R^8),\qquad
 d f_q(R^8)=-s c f_q(\bar R^8).
$$
In the first comparison the two live terms share $f_p(\bar P)^8 f_p(Q)^8$. The minus sign comes from the live term of the conjugate of $L_Q^2$. The calculation with $P,Q$ exchanged gives the second comparison.

For $c=d=1$, one coordinate of $R^8$ is divisible by both $p^2$ and $q^2$. It is the real coordinate for $s=1$ and the imaginary coordinate for $s=-1$. Both coordinates are nonzero and bounded in absolute value by $r^4$. Coprimality gives $pq\le r^2$. At a heavy corner all comparisons are of this form. Choosing $r$ to be the smallest norm gives a contradiction at every height. [Paired projection and bound](../lean/MagicSquareResearch/TripleLightSixAllHalf.lean) · [Physical corner exclusion](../lean/MagicSquareResearch/TripleLightSixAllHalfWords.lean)

## Heavy-edge reconstruction

Take $P,Q$ as the corner tags and $R$ as the other-edge tag. The corner comparison still gives $pq\le r^2$. Each corner-to-edge comparison gives a skew ratio of conjugate eighth powers with coefficient $\pm2$. Thus every prime $\ell\in\{p,q,r\}$ satisfies $\ell\equiv1\pmod8$, $2^{(\ell-1)/4}\equiv1\pmod\ell$, and $2^{(\ell-1)/8}\equiv1\pmod\ell$ if $\ell\equiv1\pmod{16}$. Prime 17 fails the quartic test. Prime 113 passes the quartic test and fails the eighth-power test.

For signs $s,t,u\in\{1,-1\}$, set
$$
 K=s(\bar P Q)^8+t(P\bar Q)^8+u(\bar P\bar Q)^8.
$$
The three light offsets give $\operatorname{Im}(KR^8)=0$. The real part of $K$ is odd and the coordinates of $R^8$ are coprime. Therefore $K=k\overline{R^8}$ for a nonzero integer $k$ with $|k|=\gcd(K_{\mathrm{re}},K_{\mathrm{im}})$. Once the two actual corner generators are fixed, the signs give at most four projective choices of $R^8$. Simultaneous reversal of $s,t,u$ replaces $K$ by $-K$. A candidate must lift to the eighth power of a Gaussian integer of odd prime norm distinct from the other two. The remaining projection is
$$
 v\operatorname{Im}(H^2)
 =s\operatorname{Im}(L_P^2)-t\operatorname{Im}(L_Q^2),
 \qquad v\in\{1,-1\}.
$$
It uses the same $s,t$ as $K$. The two equations are jointly equivalent to the integer board fit at either heavy edge for actual $P,Q,R$. A full witness also requires nonzero and distinct absolute offsets. [Exact reconstruction and content](../lean/MagicSquareResearch/TripleLightSixAllHalfEdge.lean) · [Physical edge theorem](../lean/MagicSquareResearch/TripleLightSixAllHalfPhysical.lean)

The generators $8+3i,8+5i,13+8i$ of norms $73,89,233$ pass the prime residue conditions and $pq\le r^2$. All eight choices of light signs fail the retained edge equation for those oriented words. The heavy edge remains open across unrestricted pairs of corner primes. [Kernel controls](../lean/MagicSquareResearch/TripleLightSixAllHalfControls.lean)

## Grouping a larger all-half support

At a prime of depth $2d$ the normalized indices are $3d$ at the heavy direction, zero at its minority light tag and $4d$ at both other lights. For each of the three light tags $o$, collect the oriented generators into
$$
 P_o=\prod_{\tau(i)=o}\pi_i^{d_i}.
$$
Each tag occurs, each exponent is positive, and the supports are disjoint. The three blocks are primitive with pairwise coprime odd norms greater than one. Their words are the same displayed products, and the scalar at the heavy direction is the product of their norms.

The split-component construction applies at the square of the whole norm of each block. It kills the same side as in the prime case, and the other blocks have unit images by coprimality. With the smallest tag norm in the role of $r$, the same signed comparison gives $pq\le r^2$ for the two larger block norms. Pairwise coprimality makes both inequalities $p>r$ and $q>r$ strict. This excludes a heavy corner in an all-half layout at arbitrary depth and with any finite prime support. [Composite block obstruction](../lean/MagicSquareResearch/TripleLightSixAllHalfComposite.lean) · [Physical grouping and exclusion](../lean/MagicSquareResearch/TripleLightSixAllHalfBlocks.lean)

