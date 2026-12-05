# Rank four with one balanced entry

**No full witness in the replayed ranges.** The two fixed Gaussian blocks have distinct prime norms. The other two blocks have unrestricted height. The high-norm batch has center roots greater than \(10000^2\,11000^2>10^{15}\) throughout. Lean also excludes a residue class of starred edge blocks with all three other blocks free.

## Physical signatures

Use `FourPrimeSquarefreeCensus` with the first two columns reserved for corners and the last two for edges. From the 5,376 signatures with exactly one star, 1,152 are rank deficient. The other 4,224 pass the existing physical filters and give 26 switching classes, 13 with an edge star. These are necessary signatures from the census. The filters alone do not guarantee realization. Use each canonical representative and all three choices of which full row shares the fixed status with the starred row.

The switching action permits row permutations and conjugations, independently conjugates columns, and interchanges columns within each physical pair. Row conjugations can be absorbed into the Gaussian blocks, and the census generators omit the last row flip because the simultaneous flip of all rows acts trivially on projective columns. Each fixed pair is tested in both independent conjugations, all four within-pair column orders, and all eight projection sign vectors up to simultaneous sign reversal. Gaussian unit associates have the same fourth power and balanced coefficient.

The all-unit experiment has zero stars. The residual `1:1:2:2` experiment has two stars and rank three. The free-prime experiment fixes a complementary block and considers four extreme columns. This replay uses exactly one star, rank four, and two missing full rows. [Census](../evidence/FourPrimeSquarefreeCensus.py) · [All-unit fixed factors](../lean/MagicSquareResearch/FourPrimeAllUnitFixed.lean) · [Rank-three recovery](WitnessResidualFourBlock.md) · [Extreme-prime range](WitnessExtremePrime.md)

## Eliminate the two missing blocks

Let \(A,B,C,D\in\mathbf Z[i]\) be the Gaussian blocks, with \(A\) the starred one and \(A,B\) fixed. Write \(Z=C^4\), \(W=D^4\). In the squared Gaussian word of each column, an extreme digit contributes the appropriate fourth power and a star contributes \(N(A)^2\). Conjugate the whole column when the digit of \(D\) is negative. Its projection absolute value stays fixed and the resulting word is \(W U_j(Z)\), with \(U_j=L_jZ\) or \(L_j\bar Z\). The coefficient \(L_j\) is the corresponding product from the first two rows. Lean checks the stripping identity for arbitrary columns with full digits in the last two rows.

After inserting the physical order and signs into \(V_j(Z)\), the edge equations are

\[
\operatorname{Im}(WF)=\operatorname{Im}(WH)=0,\qquad
F=V_2-V_0-V_1,\quad H=V_3-V_0+V_1.
\]

Eliminating \(W\) gives \(\operatorname{Re}(F)\operatorname{Im}(H)-\operatorname{Im}(F)\operatorname{Re}(H)=0\). For \(Z=x+iy\), write \(F=xf+yf'\), \(H=xh+yh'\). The determinant is a homogeneous quadratic in \((x,y)\). Its coefficients are \(\operatorname{area}(f,h)\), \(\operatorname{area}(f,h')+\operatorname{area}(f',h)\), and \(\operatorname{area}(f',h')\) in that order. Lean proves the quadratic identity and reuses the nonzero-kernel determinant lemma.

For \(ax^2+bxy+cy^2=0\) with \(a\ne0\), the search tests both directions \((-b\pm\sqrt{b^2-4ac}:2a)\) when the discriminant is a nonnegative integer square. With \(a=0\), it treats \((1:0)\) and the additional direction from \(bx+cy=0\) when \(b\ne0\). If the form vanishes identically, it swaps \(C,D\) and recomputes. Two identically zero forms would leave a case open. Neither a degree drop nor an identically zero form appeared in the search.

At each rational direction, take the primitive integer representative. A primitive Gaussian block of odd norm has primitive fourth power. Thus only the two signs of that representative can be the fourth power, and its norm must itself be an integer fourth power. Test both signs using two exact Gaussian square roots and check that the resulting block is primitive with a nontrivial squarefree norm coprime to the fixed norms. At a root, both errors have odd real part, since each is a sum of three terms with odd real part and even imaginary part. Hence the edge equations have a one-dimensional rational kernel with direction \(\bar F\). The same fourth-root test recovers \(D^4\). If both powers survive, the replay constructs the nine cells and checks every square, every sum, positivity, and distinctness. There is no loop over the height of either missing block. [Lean](../lean/MagicSquareResearch/WitnessOneStarRankFour.lean) · [Exact replay](../evidence/WitnessOneStarRankFour.py)

## Scope of the replay

For the smaller range, the starred representatives \(A\) are \(9+4i,8+7i,11+4i,12+7i\), with norms \(97,113,137,193\). The fixed full representatives \(B=x+iy\) have \(1\le y<x\le16\), opposite coordinate parity, coprime coordinates, and prime norm greater than 61, distinct from the starred norm. For the larger range, take the first four admissible representatives in lexicographic coordinate order from \(10000\le x\le10015, 1\le y\le32\) for \(A\), and the first eight from \(11000\le x\le11015, 1\le y\le32\) for \(B\). Here admissibility means opposite parity, coprime coordinates and prime norm. The logs list the actual representatives.

Each ordered pair of fixed representatives gives \(2^2\cdot26\cdot3\cdot4\cdot8=9{,}984\) forms. The absence of rational directions excludes every nonzero Gaussian completion in these patterns, even before testing the norms of the two missing blocks. The finite counts are exact integer computation in Python. Lean checks the reduction, the residue obstruction, and the control identities.

| Batch | Fixed norm pairs | Forms | Rational directions | Replay |
| --- | ---: | ---: | ---: | --- |
| Smaller, first two \(A\) | 46 | 459,264 | 0 | [Box 0](../evidence/WitnessOneStarRankFourBox0.log) |
| Smaller, last two \(A\) | 46 | 459,264 | 0 | [Box 1](../evidence/WitnessOneStarRankFourBox1.log) |
| Larger, first two \(A\) | 16 | 159,744 | 0 | [High 0](../evidence/WitnessOneStarRankFourHigh0.log) |
| Larger, last two \(A\) | 16 | 159,744 | 0 | [High 1](../evidence/WitnessOneStarRankFourHigh1.log) |
| **Total** | **124** | **1,238,016** | **0** | |

## Infinite exclusion and recovery control

Over \(\mathbf F_7\), every Gaussian fourth power lies on an axis. A nonzero coordinate is \(\pm(x^2+y^2)^2\) for a block \(x+iy\). If \(A^4\) is vertical and precisely one digit is balanced, the three extreme columns have a common axis parity and the balanced column has the opposite parity. This makes the offsets either three zeros and one nonzero, or three signed copies of a common nonzero residue and one zero. For an edge star, the first case contradicts the two edge equations. In the second the two corners are \(\pm K\), one edge is zero and the other is \(\pm 2K\), different from \(\pm K\) modulo 7. Lean checks this for both edge positions and every choice of the other digits. Its hypotheses require each Gaussian norm to be nonzero modulo 7 and \(\operatorname{Re}(A^4)=0\pmod7\). For example \(A\equiv 9\pm4i\pmod7\) satisfies the starred-block hypothesis. This result is independent of every height in the replay. [Determinant residue control](../evidence/WitnessOneStarRankFourModular.log)

The recovery control uses \((A,B,C,D)=(3-4i,3+4i,2-i,2+i)\) in orbit 0, with signs \((+,+,+,-)\) after orienting the last row. The determinant has directions \((7:24)\) and \((24:7)\). The first recovers \(C^4=-7-24i\) and the edge kernel recovers \(D^4=-7+24i\). The squared entries have positive roots

```text
15625 19375 10625
10625 15625 19375
19375 10625 15625
```

All eight lines sum to 732,421,875. The norms are \((25,25,5,5)\), deliberately overlapping. Only three field values occur. The control checks the actual word pattern, rank-one recovery and nine square tests. [Control](../evidence/WitnessOneStarRankFourControl.log) · [Census audit](../evidence/WitnessOneStarRankFourCensus.log) · [Lean audit](../evidence/WitnessOneStarRankFourLean.log)
