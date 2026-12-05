# A shared interior edge at center root `p²q²r`

Both depth-two prime norms are 1 modulo 8 when their interior indices share a physical edge and the third row is extreme in the other three columns. At least one of the two depth-two primes satisfies the stronger power-residue and height conditions below. There is no height limit on the input primes or on the board.

## Coefficients and orientations

The four directions are \((x,y,x+y,x-y)\). An index 1 or 3 contributes its rational prime to the Gaussian word, so the shared edge displacement is divisible by \((pq)^2\). The retained columns are the two corners followed by the other edge. Their directions reduce to \((x,-x,2x)\) if the sum edge is removed and \((x,x,2x)\) if the difference edge is removed.

Orient each retained Gaussian word to use \(R^2\), by conjugating the whole word if necessary. This simultaneously complements the two other extreme choices and preserves the absolute displacement. For each oriented word choose the projection sign from its equality of absolute displacements with the original board. Include the minus sign of the retained second corner in the sum-edge case. The three resulting integer signs \(\epsilon_i\in\{1,-1\}\) work at both moduli. With \(c=(1,1,2)\), the projections reduce to \(\epsilon_i c_i x\).

The three ordered pairs of extreme choices at \(P,Q\) are distinct, since a repeated pair would repeat an absolute displacement. The square of four possible pairs has exactly one retained pair on each of its two axes. At the \(p^2\) component, take its equal-\(P\) pair \((i,j)\) in the order \(Q^4,\bar Q^4\), and choose the component killing the opposite \(P\) side. Set \(X=f(Q^8)\), \(Y=f(\overline{Q^8})\), and \(\delta=\epsilon_i\epsilon_j\). The equation is
\[
 c_jX=\delta c_iY.
\]
If both retained indices are corners, this is \(X=\delta Y\). If \(i\) is the retained edge, it is \(X=2\delta Y\). If \(j\) is that edge, it is \(2X=\delta Y\), equivalently \(Y=2\delta X\). The equation at \(q^2\) interchanges the two roles while keeping the same three integer signs. The two compared pairs intersect in a single retained column. Both comparisons have coefficient magnitudes 1 and 2 exactly when that intersection is the retained edge. Otherwise one comparison has equal coefficients and the other has magnitudes 1 and 2.

Cross-multiplication obtains the weighted equation without dividing the common projected residue. In the split reduction the canceled factor is the product of the eighth power of the surviving \(P\) component and the fourth power of the \(R\) component. Both are units. In particular the latter has coprime rational norm. The ratio used below divides only by the unit image of the conjugate of \(Q\), or by the conjugate choice for the reversed orientation.

## Prime restrictions

At a comparison of magnitudes 1 and 2 at \(p^2\), take a ratio \(t\) of conjugate images of \(Q\), choosing the orientation so that \(t^8=\pm2\). Modulo \(p\) this makes \(2\) or \(-2\) a square. Since a prime of the board is 1 modulo 4, the supplement to quadratic reciprocity gives \(p\equiv1\pmod8\). Fermat's theorem then gives \(2^{(p-1)/4}=1\) in \(\mathbb F_p\). If \(p\equiv1\pmod{16}\), it also gives \(2^{(p-1)/8}=1\). The existing skew norm exclusion gives \(6p^2<q^8\), for either assignment of the coefficient 2.

In a mixed case, suppose the comparison at \(p^2\) has equal coefficients and the comparison at \(q^2\) has magnitudes 1 and 2. At \(p^2\) any ratio \(t=f(Q)/f(\bar Q)\) satisfies \(t^8=\pm1\). If \(t^4=1\), then \(t^2=\pm1\) because the residue ring has odd prime modulus squared. This makes \(p^2\) divide a coordinate of \(Q^2\). The two factorizations of those coordinates and the coprime rational norms give \(p^4\le2q\). Squaring contradicts \(6q^2<p^8\), so \(t^4\ne1\) at the prime square.

If \(p\equiv5\pmod8\), the reduced ratio has order dividing \(\gcd(16,p-1)=4\). Reduction forces the positive sign in \(t^8=\pm1\). Factoring \(t^8-1\) and using the unit criterion modulo \(p^2\) gives \(t^4=\pm1\), with the negative possibility excluded by reduction once more. Hence \(t^4=1\) already at the prime square, a contradiction. This proves \(p\equiv1\pmod8\) for the equal-coefficient row as well. In the surviving mixed case the ratio has order 8 or 16 at the prime square. The same results apply with \(p,q\) interchanged.

## Formal result and controls

- `square_conditions` applies to the actual integer array with eight magic lines and its four physical Gaussian words. It includes the two local comparisons, the two residue classes modulo 8, and the skew-prime conditions for at least one modulus. Primitivity follows from the five factors of the center root. [Physical bridge](../lean/MagicSquareResearch/ThreePrimeSharedEdgeBridge.lean)
- `skew_prime`, `skew_height`, and `mixed_pure_prime` give the arithmetic restrictions. Both orientations of a skew comparison enter the same height bound. [Arithmetic](../lean/MagicSquareResearch/ThreePrimeSharedEdgeCore.lean)
- At \(p=73\) the component sends \(i\) to \(776\) modulo \(73^2\). The norm-17 generator \(1+4i\) passes the skew equation modulo 73 and fails at its square. The prime-norm generator \(74+99i\), of norm 15277, satisfies one of the exact skew equations at \(73^2\). The inactive image of \(8+3i\) is nonzero with square zero, and 17 shows that the residue class 1 modulo 8 alone is insufficient. [Controls](../lean/MagicSquareResearch/ThreePrimeSharedEdgeControls.lean)

The remaining branch consists of two skew comparisons, or one skew comparison and an equal-coefficient ratio of order 8 or 16 at the other prime square. These local necessary conditions leave the simultaneous global equations open.

