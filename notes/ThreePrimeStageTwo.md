# Physical exclusions for the second prime-support stage

Schwarz's second stage first excludes 27 named signatures for a center root \(e=p^2qr\). The staged replay and the Lean catalogue match the same 27 keys, names, and signed matrices. Every exclusion below starts from Gaussian generators of the three distinct split prime norms and the four displacements of the actual named layout. [Pinned proof, equations (5), (8), and (13)–(16)](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md#L134-L445) · [Ledger match](../evidence/logs/ThreePrimeStageTwoLedger.log)

## Bounds from the retained words

Let \(K_o=2\) for an omitted corner and \(K_o=3\) for an omitted edge. The retained physical relation has coefficients of absolute values \(2,1,1\) or \(1,1,1\), respectively. Write \(E=p^4q^2r^2\) for the common norm of the four words. The existing `layout_common_factor` bound is \(N(g)^2<K_o E\) for a primitive odd-norm common Gaussian divisor \(g\) of the retained words. It comes from the signed sum of the three squared words being real, together with the rational norm content and the halving of the corner-omission sum.

When the aligned row is \(q\), every retained word contains \(g=\bar a^3 b_0^2\) with \(b_0=b\) or \(\bar b\), since the first-row factor is \(\bar a^4\) or \(a\bar a^3\). The primitive product has norm \(p^3q^2\) and gives \(p^2q^2<K_o r^2\). The reversed lower roles give \(p^2r^2<K_o q^2\). When the aligned row is \(p\) and the \(q\)-row contributes its balanced column with similarly oriented remaining extremes, the common divisor is \(\bar a^4b_0\), of norm \(p^4q\). This gives \(p^4<K_o r^2\). Primitivity follows from the odd, distinct prime norms. [Aligned quotient bounds](../lean/MagicSquareResearch/ThreePrimeStageTwoQuotient.lean)

For the exceptional \(r\)-edge, align the two corners by conjugation so that their residual factors become \(A X\) and \(A\bar X\). The exact common factor \(A\) contains \(\bar c^2\). The remaining monomial \(X\) has norm \(p^m q^n\), with \(m,n\) the differences of the oriented exponents in the two corners. The sign of the edge, including its order among the two edges, is handled by the existing `edge_bound`. The two nonzero coordinates of \(X^2\) come from projection at one of its nontrivial prime powers. The result is \(r^4<2p^m q^n\). The six factorizations used here all reduce directly to the given named corner words. [Exceptional edge](../lean/MagicSquareResearch/ThreePrimeStageTwoEdge.lean)

In the two remaining ECE signatures, deleting column 2 leaves the \(q\)-exception at column 0. The signed sum of the squared retained words is \(A L\in\mathbb Z\), with \(A=\bar a^8\bar b^2\). As \(A\) is primitive, its norm divides that integer, so \(\bar A\mid L\). Project modulo the Gaussian prime power killing \(b^2\). The exceptional term vanishes, and canceling the unit \(\bar b^2 c^2\) compares \(c^2\) with \(\bar c^2\) up to sign. Then \(q^2\) divides a nonzero coordinate of \(c^2\). The other coordinate is nonzero and \(N(c^2)=r^2\), giving the strict inequality \(q^2<r\). [Divisor comparison](../lean/MagicSquareResearch/ThreePrimeStageTwoDivisor.lean)

## Exclusion and completeness

| Bounds used | Keys |
| --- | --- |
| Two aligned quotients | 88, 100, 1781, 2445 |
| Aligned quotient and exceptional \(r\)-corner | 97, 99, 115, 117, 469, 767, 2150, 2158, 2322, 2396 |
| Aligned quotient and exceptional \(r\)-edge | 101, 103, 105, 223, 1782, 1784, 1904, 1986, 2442, 2444 |
| Aligned \(p\)-quotient, exceptional \(r\)-edge, exceptional \(q\)-corner | 2319 |
| Aligned \(p\)-quotient, exceptional \(r\)-edge, balanced divisor comparison | 2315, 2321 |

The proof of key 2319 uses the corner bound selected by the exact arithmetic replay. Keys 2315 and 2321 use the aligned \(p\)-quotient in place of the replay's first-row dominance bound. Combining it with the edge bound gives \(r^2<6q\). The divisor comparison then gives \(q^4<r^2<6q\). The bounds with \(K_o=2\) may safely be weakened to \(3\) at the point of forming a contradiction. All final contradictions use only \(p,q,r\ge5\), which follows for primes \(1\bmod4\). The corner bounds reuse `named_corner_height`. [Integer combinations](../lean/MagicSquareResearch/ThreePrimeStageTwoArithmetic.lean)

`stage_two_no_layout` excludes every pair in the displayed list, and `stage_two_excludes_key` takes any named layout already certified as a member of the full catalogue. `certified_square_avoids` consumes the existing `CertifiedSquare` and handles both orderings of the two lower prime norms. The kernel checks that there are 27 distinct listed keys and that each pair is a catalogue entry. The separate replay match checks that these are exactly the records first eliminated at stage two at the pinned revision. [Lean theorem and list](../lean/MagicSquareResearch/ThreePrimeStageTwo.lean) · [Kernel log](../evidence/logs/ThreePrimeStageTwo.log)

The audit uses Lean 4.33.1 on the verification machine. Compile Quotient, Edge, Divisor, and Arithmetic before Inputs, then CornerCases, EdgeCases, and ECECases before the final module. Each invocation uses `lake build +MagicSquareResearch.NAME`. The finite replay match uses `python ThreePrimeStageTwoLedger.py`. [Digest manifest](../evidence/logs/ThreePrimeStageTwoSHA256.txt)

