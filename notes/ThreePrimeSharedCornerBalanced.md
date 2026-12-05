# A shared interior corner with a retained balanced simple-prime index

For center root \(p^2q^2r\), put the indices 1 or 3 of both depth-two rows at the same physical corner \(s\). Put the middle index of the simple-prime row at a distinct column \(t\). In every surviving layout \(t\) is an edge. Orient the two columns \(u,v\) outside \(\{s,t\}\) so that both contain \(R^2\), where \(R\) has norm \(r\). The two columns must then change sides at **both** \(P\) and \(Q\), and the norms satisfy
\[
  r\equiv1\pmod8,\qquad 2(pq)^4<r^4,\qquad 6r^2<(pq)^8.
\]
There is no height cap on any input prime.

## Physical reductions

Primitivity allows only one interior column per row. The shared corner displacement is divisible by \((pq)^2\). The balanced column contains \(R\bar R=r\) and its displacement is divisible by \(r^2\). The existing five-factor overlap theorem gives the general valuation alternatives. The Gaussian words here identify the actual columns in those alternatives. [OffsetProductOverlapFive](../lean/MagicSquareResearch/OffsetProductOverlapFive.lean)

Modulo the square of a prime that kills a corner, the retained directions have one common magnitude up to sign. Removing a physical edge instead gives retained magnitudes \(1,1,2\) times a common residue. The projection signs are chosen over the integers and kept at all moduli. The split reduction cancels the square of a common active factor only after proving it is a unit and proving that the conjugate square vanishes. At the balanced simple-prime modulus this leaves either an equal-coefficient comparison when \(t\) is a corner, or a one-to-two comparison when \(t\) is an edge. Both coefficient assignments and their signs are included. [Local comparison](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedLocal.lean)

## Number of side changes

If neither side changes between \(u,v\), the oriented words coincide and the physical displacements repeat in magnitude.

Suppose only the \(P\) side changes. Conjugate the second word to align both \(P\) sides. Its \(Q\) and \(R\) sides then reverse, so the balanced word, oriented to the same \(P\) side, matches the \(Q\) side of one of the two words. At \(p^2\) this compares \(R^4\) or \(\bar R^4\) with the balanced factor \(r^2\), in the split component. The norm identity and a unit cancellation reduce it to agreement of conjugate squares up to sign. Factoring either coordinate of \(R^2\) gives \(p^4\le 2r\). At \(r^2\), the original two words compare the conjugate eighth powers of \(P\). If \(t\) is a corner this gives \(r^4\le2p^4\), incompatible with \(p^4\le2r\) for odd prime norms. If \(t\) is an edge the skew bound gives \(6r^2<p^8\), incompatible with \(p^8\le4r^2\). The argument also covers a change only at \(Q\).

If both sides change, let \(Z=PQ\) with the orientations from \(u\) and let \(c=pq\). In the original orientation the two words contain \(Z^4\) and \(\bar Z^4\), both with \(R^2\). Conjugating the second word aligns both depth-two sides and leaves opposite \(R\) sides. At \(p^2\) and \(q^2\) the same signed equation on this pair compares \(R^4\) and \(\bar R^4\). Thus \(c^2\) divides one of the nonzero coordinates of \(R^4\). If \(r^4\le2c^4\), that coordinate must have absolute value exactly \(c^2\). The other coordinate would then square to the positive difference \(r^4-c^4\), contrary to Fermat's fourth-power difference theorem. The comparison at \(r^2\) in the original orientation gives \(r^4\le2c^4\) at a corner, excluding that position. At an edge it gives \(6r^2<c^8\). The edge residue class follows from the existing theorem for a center prime dividing an edge offset. [Patterns](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedPatterns.lean) · [Edge residue theorem](../lean/MagicSquareResearch/ResidueBranches.lean)

## Formal statement and controls

The declaration `square_conditions` applies to the actual integer array with eight magic lines and its four physical Gaussian words. It obtains primitivity from the five factors of the center root. Its side assertions hold for any ordering of the two remaining columns. [Physical theorem](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedBridge.lean)

The norm-661 generator \(25+6i\) shows why the signs must agree across the two moduli. Its fourth real coordinate is divisible by \(17^2\) and its fourth imaginary coordinate by \(5^2\), while neither is divisible by \((17\cdot5)^2\). The norm-641 generator \(25+4i\) shows that the balanced factor used with the squared projection must be \(r^2\), since its component at modulus 25 distinguishes \(641^2\) from \(641^4\). [Lean controls](../lean/MagicSquareResearch/ThreePrimeSharedCornerBalancedControls.lean)

The remaining case is a balanced edge with both depth-two sides changing, at prime norms within the displayed bounds. The global equations in that case remain open.

