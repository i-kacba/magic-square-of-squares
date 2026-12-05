# Exclusion of the balanced edge at a shared exceptional corner

Let the center root be \(p^2q^2r\). Suppose the depth-two indices are both 1 or 3 at a shared corner \(s\), and the \(r\)-index is 1 at a different column \(t\). The previous reduction forces \(t\) to be an edge, \(r\equiv1\bmod8\), and \(2(pq)^4<r^4\). It also forces both depth-two sides to change between the other corner \(u\) and other edge \(v\) after orientation at \(R\). [Previous reduction](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedBridge.lean)

Orient \(s,u,v\) by conjugating each whole word as needed so that it contains \(R^2\). Choose \(P,Q\) from the orientations at \(u\), so the orientations at \(v\) are their conjugates. The indices \(i,j\) at \(s\), relative to \(P,Q\), still lie in \(\{1,3\}\). Set
\[
  T=P^iQ^j,\qquad D=P^{4-i}Q^{4-j}.
\]
The three words have forms \(R^2T\bar D,\ R^2TD,\ R^2\overline{TD}\) at \(s,u,v\). The exponents of \(P,Q\) vary independently over the four combinations.

## Simultaneous projections

The \(r\)-block at \(t\) is the rational integer \(r\), so \(r^2\mid d_t\). The previous reduction uses \((pq)^2\mid d_s\). These divisibilities locate the relevant columns in the valuation classification. [Valuation classification](../lean/MagicSquareResearch/OffsetProductOverlapFive.lean)

Write the integer offsets as \(d=(x,y,x+y,x-y)\). In each layout the coefficients are as follows.

| \(s\) | \(t\) | \(d_s\) | \(d_v\) |
| --- | --- | --- | --- |
| 0 | 2 | \(-d_u+d_t\) | \(-2d_u+d_t\) |
| 0 | 3 | \(d_u+d_t\) | \(2d_u+d_t\) |
| 1 | 2 | \(-d_u+d_t\) | \(2d_u-d_t\) |
| 1 | 3 | \(d_u-d_t\) | \(2d_u-d_t\) |

Choose signs \(e_s,e_u,e_v\in\{1,-1\}\) over the integers, with \(d_k=e_k\operatorname{offset}(W_k)\). Let \(\alpha\) be the coefficient of \(d_u\) in the \(s\) equation and \(2\beta\) its coefficient in the \(v\) equation. At modulus \(r^2\) take the component \(f\) with \(f(\bar R)^2=0\) and \(f(R)\) a unit. The conjugate component exchanges the killed and active factors and gives the same signed comparisons. The norms of \(T,D\) involve only \(p,q\), so their component values are units. The first equation reduces by cancelling \(f(R^2T)^2\), the second by cancelling \(f(R^2)^2\). Thus
\[
 e_s f(\bar D)^2=\alpha e_u f(D)^2,\qquad
 e_v f(\overline{TD})^2=2\beta e_u f(TD)^2 .
\]
Both equations use the same \(e_u\). Substituting the first into the second and cancelling the units \(e_u\) and \(f(D)^2\) gives
\[
 \alpha e_v f(\bar T)^2=2\beta e_s f(T)^2.
\]
[Signed equations and unit cancellations](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedFinishLocal.lean)

## Contradiction

The first comparison gives \(r^2\) divisibility of one coordinate of \(D^2\). For \(D=a+bi\), the two coordinates are \((a-b)(a+b)\) and \(2ab\). Since \(r\) is odd and does not divide \(N(D)=a^2+b^2\), the valuation is concentrated in one factor, which must be divisible by \(r^2\). Primitivity and odd norm greater than one ensure both coordinates of \(D^2\) are nonzero. This gives \(r^4\le 2N(D)\).

The simultaneous comparison gives the signed factor-two condition on \(T^2\). Its two coordinates are also nonzero, and the skew estimate gives \(6r^2<N(T)^2\), hence \(r\le N(T)\). Since \(N(D)N(T)=(pq)^4\), the two projections give
\[
 r^5\le 2(pq)^4<r^4 .
\]
The first projection already contradicts the lower bound on \(r^4\), since \(N(D)\le(pq)^3\). The simultaneous computation also places the skew condition on the complementary block algebraically, with its sign tied to the same corner projection. [Norm estimates](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedFinishNormalized.lean)

The theorem on the original integer board is `square_excluded`. It includes all four placements in the table and all four pairs of indices in \(\{1,3\}^2\). The corollary `shared_corner_excluded` combines this with `DoubleInterior.square_excluded` and covers every simple-prime index at a shared exceptional corner. [Physical theorems](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedFinish.lean)

The first control uses \(x=1,y=24\) to distinguish the coefficients \(-1\) and \(+2\) in the same residue calculation. The second uses \(f(i)=38\bmod289\), \(T=-22-7i\) and \(D=1+578i\). It checks that both displayed comparisons can hold as congruences, and that changing the sign of \(+2\) on the complementary block changes the result. These are arithmetic instances. [Lean controls](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedFinishControls.lean)

