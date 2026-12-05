# Physical exclusions for the last two stage-four rows

The pinned Schwarz revision is `d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`. Its two certificates have the form \(4C_p+E_r(3,0,2)+3H_o^{(++-)}\). Both use the same corner factors, the same exceptional \(r\)-edge at column 2 and a different omitted corner. [Source, equations (5), (8), (23) and Section 7](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md#L141-L592)

- **225** is `I0:0000/0101/00*1`. Its rows are \((-1,-2,-2,-2)\), \((-1,1,-1,1)\) and \((-1,-1,0,1)\). Delete column 1 and conjugate the last of the retained words \(0,2,3\) to obtain the primitive common factor \(\bar b^2\bar c\).
- **229** is `I0:0000/0110/00*1`. Its rows are \((-1,-2,-2,-2)\), \((-1,1,1,-1)\) and \((-1,-1,0,1)\). Delete column 0 and conjugate the last of the retained words \(1,2,3\) to obtain \(b^2\bar c\).

In both cases the corner words are \(AX,A\bar X\) with \(A=\bar c^2\bar a^3\) and \(X=a\bar b^2\). The existing exceptional-edge comparison gives \(r^4<2pq^2\). The anomalous first-row corner gives \(p^{16}<4q^4r^4\), the fourth power of \(C_p\). The common factor of norm \(q^2r\) on the retained triple gives \(q^2<2p^4\) after cancelling \(q^2r^2\). Thus \(p^{16}<8pq^6<64p^{13}\), contradicting \(p\ge5\).

The formal entry point is `StageFour.stage_four_excludes_key` for `StageFour.stageFourKeys`. The theorem `StageFour.certified_square_avoids` explicitly applies it in both orders of the two lower norms. The bounds apply to the real signed layouts, whose projections include both edge orders. [Proof](../lean/MagicSquareResearch/ThreePrimeStageFour.lean)

The content census already excludes the other seven stage-four keys, namely 61, 351, 475, 717, 849, 1988 and 2316. The replay checks the pinned source digests, the exact signed matrices, the edge contents and the retained signs. The Lean audit checks the theorem's axioms and the scope on the ledger snapshot with 30 remaining rows. Filtering the two new keys leaves 28 rows in that snapshot. [Replay](../evidence/logs/ThreePrimeStageFourScope.log) · [Lean audit](../evidence/logs/ThreePrimeStageFourAudit.log)
