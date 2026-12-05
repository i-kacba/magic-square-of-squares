# The exceptional edge at center root \(p^2q^2r\)

Put the indices 1 or 3 for both depth-two primes at the same physical edge \(s\). The corner, corner and opposite edge displacements are retained. The result on the original integer board excludes every retained position for the middle index of \(r\). In the remaining branch the retained \(r\)-indices are all extreme, and the dyadic conditions below apply whether the index at \(s\) is middle or extreme.

## A retained middle index at \(r\)

Let \(t\ne s\) be the balanced column. Let \(u\) be a remaining corner and \(v\) the fourth column. Write \(d=(x,y,x+y,x-y)\). At a modulus killing \(d_t\), the absolute coefficients on the columns \((s,u,v)\) are \((1,1,1)\) when \(t\) is a corner and \((2,1,1)\) when \(t\) is the edge opposite \(s\). The sign corrections for the reference \(y\) when \(t=0\) and \(x\) otherwise are

| \(t\) | Negative retained coefficient | Magnitude-two column |
| --- | --- | --- |
| 0 | 3 | none |
| 1 | none | none |
| 2 | 1 | 3 |
| 3 | none | 2 |

Choose the three integer signs once, including the sign corrections. The rational block at \(t\) gives \(r^2\mid d_t\). Conjugate \(s,u,v\) as needed to put \(R^2\) in all three words. When their other factors are \(W,U,V\), the two comparisons in the split component at \(r^2\) are
\[
  f(W)^2=e_s e_u\,w_s f(U)^2,\qquad
  f(V)^2=e_v e_u f(U)^2.
\]
Here \(w_s\) is 1 or 2 as in the table. Both comparisons cancel the same live image of \(R^4\), whose conjugate image vanishes. [Signed reduction](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBalancedLocal.lean)

Identical orientations at \(u,v\) repeat an absolute displacement. For one change, say at \(P\), orient the balanced word to match the \(P,Q\) factors at one of \(u,v\), using whole-word conjugation. At \(p^2\), the balanced factor and the corresponding extreme factor give either \(p^4\le 2r\) or \(6p^2<r^2\), depending on the physical coefficients of that pair. The pure comparison between \(u,v\) at \(r^2\) gives \(r^4\le 2p^4\), which contradicts either alternative. The argument exchanges \(P,Q\) for a change at \(Q\).

For two changes select \(P,Q\) from \(u\) and put \(T=P^iQ^j\), \(D=P^{4-i}Q^{4-j}\), with \((i,j)\in\{1,3\}^2\) determined by the oriented word at \(s\). The three blocks \(W,U,V\) are \(T\bar D,TD,\overline{TD}\). The first equation cancels \(f(T)^2\); substituting the resulting relation into the second cancels \(f(D)^2\). Both are units because \(r\) is distinct from \(p,q\). The exact output is
\[
 f(\bar D)^2=e_s e_u w_s f(D)^2,\qquad
 e_s e_u w_s f(\bar T)^2=e_v e_u f(T)^2.
\]

- **Balanced corner.** Here \(w_s=1\). Both comparisons give a coordinate divisible by \(r^2\) in the respective squares. The factorizations of those coordinates give \(r^4\le 2N(D)\) and \(r^4\le 2N(T)\). Their product gives \(r^4\le 2(pq)^2\). At \(p^2,q^2\), the pair \(u,v\) has weights 1 and 2. Conjugate \(v\) to align both depth-two factors. The two depth-two moduli then yield a single signed skew norm of \(R^4\) divisible by \((pq)^2\). The existing skew norm gap gives \(6(pq)^2<r^4\).
- **Balanced opposite edge.** The two remaining columns are corners. At \(r^2\) their pure comparison gives \(r^4\le 2(pq)^4\). The two coupled block relations also record the reciprocal one-to-two comparisons on \(D\) and \(T\). At \(p^2,q^2\) the two corners have equal coefficients, with one common sign across these moduli. Thus \((pq)^2\) divides a single coordinate of \(R^4\), and the fourth-power difference obstruction gives \(2(pq)^4<r^4\).

[Norm estimates](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBalancedArithmetic.lean) · [Orientation cases](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBalancedPatterns.lean) · [Original board](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBalanced.lean)

## Remaining extreme orientations

Orient the three retained words with \(R^2\). Their chosen \(P,Q\) sides are three distinct vertices of the Boolean square. The vertex adjacent to both others may be the retained edge, yielding two comparisons of weights 1 and 2. It may also be a corner, yielding one comparison of weights 1 and 2 and one equal-weight comparison, with the roles of \(p,q\) determined by the legs. The existing prime-square restrictions apply to these patterns.

There is an exact recovery condition from the retained edge equation. Write the three retained squared depth-two blocks as \(B_0,B_1,B_2\), each of norm \((pq)^8\). The signed edge equation gives \(B=\pm B_0\pm B_1\pm B_2\) with \(\operatorname{Im}(BR^4)=0\). Its real coordinate is odd. The coordinates of \(R^4\) are coprime, so \(B=k\overline{R^4}\) for a nonzero integer \(k\). Hence \(N(B)=k^2r^4\), and the sum of three equal-length Gaussian blocks gives \(r^4\le 9(pq)^8\). [Exact retained equation](../lean/MagicSquareResearch/ThreePrimeSharedEdgeRecovery.lean)

The fourth-power imaginary coordinates of the generators of \(p,q\) must have **identical dyadic divisibility**. If \(2^k\) divides them, then \(2^{k+1}\) divides \(\operatorname{Im}(R^4)\). To see this, the retained squared depth-two factors are products of squares of conjugates of \(P^4,Q^4\). Their real coordinates are odd and their imaginary coordinates vanish modulo \(2^{k+1}\). The exact signed equation between the retained edge and the two corners then makes an odd multiple of \(\operatorname{Im}(R^4)\) vanish modulo \(2^{k+1}\). The offset at the exceptional edge also vanishes at that modulus. Its squared depth-two factors have the form \((pq)^2\) times a product of sides of \(P^4,Q^4\). The remaining factor has odd real coordinate and zero imaginary residue, whether the simple-prime index there is extreme or balanced. Consequently \(2^{k+1}\) divides either both imaginary coordinates of \(P^4,Q^4\) or neither, given their common divisibility by \(2^k\). Induction gives the stated condition at every level.

The examples of norms 17 and 73 show that the previously proved classes \(p,q\equiv1\bmod8\) permit different dyadic levels. Their fourth powers have imaginary coordinates \(240\) and \(5280\). The separate sign control distinguishes the negative unit coefficient from the positive double coefficient in the balanced calculations. These are arithmetic instances. [Remaining conditions](../lean/MagicSquareResearch/ThreePrimeSharedEdgeExtreme.lean) · [Dyadic proof](../lean/MagicSquareResearch/ThreePrimeSharedEdgeDyadic.lean) · [Controls](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBalancedControls.lean)

