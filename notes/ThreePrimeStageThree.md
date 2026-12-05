# Physical exclusions for the third prime-support stage

Attribution for the workshop proof is Kacper / i-kacba.

At the pinned Schwarz revision, the third stage first excludes ten signatures. The combined stage-one reduction covers 90, 102, 471, and 758. The common-content census covers 477. The stage-two and full-row stage-one lists have empty intersections with the ten. The five rows below are the exact difference. The scope replay matches the names, keys, and signed matrices and records the digests of the input lists. [Schwarz, equations (8) and (18)](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md#L450-L500) · [Scope replay](../evidence/logs/ThreePrimeStageThreeScope.log)

## Bounds on actual layouts

For each retained lower pair, the two full rows agree up to a single orientation switch. The corresponding primitive common factor is the square of \(b c\) or \(b\bar c\), up to conjugation in each word. The existing `lower_pair_height` gives \(q^2r^2<2p^4\) for the three corner omissions used here.

For the first-and-middle pair the retained columns have constant full indices in both rows. Their common primitive divisor is \(\bar a^4 b^2\) or \(\bar a^4\bar b^2\), of norm \(p^4q^2\). The existing `ContentCensus.named_exponent_bound` gives \(p^4q^2<K_o r^2\), where \(K_o=2\) after deleting a corner and \(K_o=3\) after deleting an edge.

In the first-row exceptional edge cases, the first-row factor of column 2 is \(a\bar a^3\). Its squared-word difference vanishes in the split component modulo \(p^2\). The two full corner words are \(A X,A\bar X\); the common factor \(A\) contains \(\bar a^4\). The residual \(X\) is \(\bar c^2\) for 1783 and 2027, and \(\bar b^2c\) for 2152. Projection at a prime of its support shows both coordinates of \(X^2\) are nonzero. The existing `edge_bound` then yields \(p^4<2N(X)\). The exceptional \(r\)-edge cases reuse `StageTwo.r_edge_quotient` after orienting their actual corner words. [Common bound and first edge](../lean/MagicSquareResearch/ThreePrimeStageThreeBounds.lean)

## Exact list

| Key | Named word | Composite omission | Edge bound | Contradiction |
| --- | --- | --- | --- | --- |
| 231 | `I0:0000/0111/00*1` | \(G0_{01}\) | \(r^4<2pq^2\) | \(p^3r^2<4\) |
| 1783 | `I2:0000/0001/0101` | \(G1_{12}\) | \(p^4<2r^2\) | \(q^2<4\) |
| 1946 | `I2:0000/0010/010*` | \(G2_{01}\) | \(r^4<2p^4q^2\) | \(r^2<6\) |
| 2027 | `I2:0000/0011/0100` | \(G0_{12}\) | \(p^4<2r^2\) | \(q^2<4\) |
| 2152 | `I2:0000/0110/*001` | \(G0_{12}\) | \(p^4<2q^2r\) | \(r<4\) |

All five results start from the signed named layout, distinct prime norms, and the split-prime congruences \(p,q,r\equiv1\bmod4\). The floor five is deduced from primality and those congruences. The kernel checks the five catalogue entries and the direct implications in `stage_three_no_layout`. The combined catalogue entry point is `stage_three_excludes_key` for `stageThreeKeys`. The physical square entry point is `certified_square_avoids`, which uses either order of the two lower prime norms. [Layout theorems](../lean/MagicSquareResearch/ThreePrimeStageThree.lean) · [Lean audit](../evidence/logs/ThreePrimeStageThree.log)

Build `ThreePrimeStageThreeBounds` before `ThreePrimeStageThree`, using `lake build +MagicSquareResearch.NAME` on the verification machine. The scope command is `python ThreePrimeStageThreeScope.py`. [Digest manifest](../evidence/logs/ThreePrimeStageThreeSHA256.txt)

