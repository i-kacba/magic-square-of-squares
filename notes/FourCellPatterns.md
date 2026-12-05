# Four entries and the sums of pairs

Write the entries as $m+i a+j b$ with $i,j$ independently in $\{-1,0,1\}$. For nonzero corner offsets put $A=\max(|a|,|b|)$ and $B=\min(|a|,|b|)$.

| Successive gaps of four increasing entries | All possible ratios $A/B$ |
|---|---|
| $s,s,s$ | $1,4/3,3/2,2,3,4$ |
| $s,2s,s$ | $1,4/3,3/2,2,3,4,6$ |

Here $s>0$. The equivalences hold for integer grids at every scale, including grids with coincident values elsewhere. The first and last entries differ by $ns$, where $n=3$ or $4$. Subtracting $n$ times the first lattice step from the endpoint difference gives an integer relation $cA+dB=0$ with $|c|,|d|\le 2n$. If its coefficient vector were zero, $n$ times each component of the first lattice step would have magnitude at most two. The first step would vanish. Thus $A/B=|d|/|c|$ with both numbers between one and eight. The kernel tests the four entries at all of those ratios. Scaling transports each result in both directions. [Geometric equivalence](../lean/MagicSquareResearch/FourCellPatterns.lean)

On a board of positive squares, Fermat's four-square progression theorem excludes the first row. The second row has entries $M-2s,M-s,M+s,M+2s$. The symmetric four-square obstruction implies $s=0$. All seven ratios are therefore forbidden for a distinct positive eight-line board. The tests impose no bound on a corner, center, or prime. [Physical exclusion](../lean/MagicSquareResearch/FourCellSquareRatios.lean)

Two sums of two entries can coincide only if their two coefficient sums agree separately. Subtracting the sums gives a relation with both coefficients of magnitude at most four. The possible ratios for such a nonzero relation are exactly the six in the first row. Consequently the 81 ordered pairs attain 25 distinct sums. There are exactly eight nonconstant three-term arithmetic progressions up to reversal. The physical center is the midpoint of four and each physical corner is the midpoint of one. No edge cell is a midpoint. [Pair sums and progressions](../lean/MagicSquareResearch/FourCellPairSums.lean)

The classification exhausts these two specified patterns of four entries. Global existence remains open.
