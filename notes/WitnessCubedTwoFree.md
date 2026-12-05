# Two free prime blocks at a cubed center factor

The experiment considers center roots \(p^3qr\) for distinct odd split primes. The rows for \(q,r\) are extreme in all four columns. The row at \(p\) has one index in \(\{1,2,4,5\}\) and three indices in \(\{0,6\}\). The replay excludes this layout for four specified cubed prime generators, with no bound on either free prime. [Search log](../evidence/WitnessCubedTwoFreeSearch.log)

The earlier prime-power recovery fixed all of the complementary block and recovered a single missing prime power. Here only the cubed generator is fixed. The previous rank-three double-pair and rank-four one-star experiments use different squarefree profiles. [Prime-power recovery](WitnessPrimePowerRecovery.md) · [Double pair](WitnessResidualFourBlock.md) · [One star](WitnessOneStarRankFour.md)

## Physical words and the elimination

Let \(P,Q,R\in\mathbf Z[i]\) have norms \(p,q,r\). Use the four displacement positions \((a,b,a+b,a-b)\) in order. The factor at \(p\) in a squared column with index \(t\) is

\[C_t=P^{2t}\bar P^{12-2t}.\]

At a column with a negative extreme at \(r\), conjugate the whole column. This maps its \(p\) index to \(6-t\), complements its \(q\) extreme, and preserves its displacement magnitude. Set \(Z=Q^4\), \(W=R^4\). Each column has the form \(W C_t\operatorname{side}(Z)\), with `side` choosing \(Z\) or \(\bar Z\). Each signed projection has an independent sign. Lean connects this formula to the physical index words at exponents \((3,1,1)\). [Physical indices](../lean/MagicSquareResearch/ThreeBlockBinaryWords.lean) · [Reduction](../lean/MagicSquareResearch/WitnessCubedTwoFree.lean)

For the four signed stripped columns \(V_j(Z)\), put \(F=V_2-V_0-V_1\), \(H=V_3-V_0+V_1\). The two edge equations are \(\operatorname{Im}(WF)=\operatorname{Im}(WH)=0\). For a nonzero \(W\), the determinant \(\operatorname{area}(F,H)\) must vanish. Writing \(Z=x+iy\) makes it an integral homogeneous quadratic \(Ax^2+Bxy+Cy^2\). For \(A\ne0\), both directions are explicitly \((-B\pm\sqrt{B^2-4AC}:2A)\) when the discriminant is an integer square. For \(A=0\), the replay factors \(y(Bx+Cy)\) and includes \((1:0)\).

Reduce each direction to a coprime integer pair. The fourth power of a primitive Gaussian integer of odd norm is primitive, so only the two signs of the direction can be the fourth power. Check its norm, then perform two exact Gaussian square roots and confirm that the recovered norm is a new split prime. Once \(Z\) is known, both errors have odd real part. The kernel for \(W\) is the line of \(\bar F\), to which the same fourth-root test applies. For each prime completion the replay checks all nine square roots, all eight line sums, positivity and distinctness. [Replay](../evidence/WitnessCubedTwoFree.py) · [Fourth-power primitivity and norm](../lean/MagicSquareResearch/WitnessResidualFourBlock.lean)

## Identically zero determinants and collisions

If the first determinant vanishes identically, switch the roles of the two free generators. Conjugate the stripped coefficients in the negative \(q\) group and reverse their projection signs. This represents the same physical layout with the roles exchanged.

Write the first errors as \(F=A_+ Z+A_-\bar Z\), \(H=B_+ Z+B_-\bar Z\). With two identically zero determinants, evaluation at \(1,i,1+i\) gives

\[
  \operatorname{area}(A_+,B_+)=\operatorname{area}(A_-,B_-)=0,
  \qquad A_-B_+=B_-A_+.
\]

Consequently the two equations on \((WZ,W\bar Z)\) have rank at most one. For example, if \(A_+\ne0\), the first area equality yields \(B_+=kA_+\) for a rational \(k\), and the cross equality gives \(B_-=kA_-\). If \(A_+=0\) and \(A_-\ne0\), the cross equality gives \(B_+=0\) and the second area equality supplies the proportionality. The first equation is nonzero because its three coefficients at \(Z=1\) sum to an odd real part. Lean checks the area and cross identities.

In a noncolliding layout each sign group has distinct indices. The groups have sizes \(2+2\) or \(3+1\), because there are only three possible indices in the four columns. Distinct indices in the same group give nonparallel coefficient vectors. Their ratio is a nontrivial power of \(P/\bar P\), with opposite valuations at the two Gaussian primes over \(p\). A real ratio for equal norms would be \(\pm1\), which has zero valuations.

For \(2+2\), any group has two independent coefficient vectors, and the two physical equation coefficients of any pair of columns are independent. For \(3+1\), eliminate the singleton. A singleton edge leaves a sum of three signed vectors with odd real part. A singleton corner leaves a combination with absolute weights \((2,1,1)\). Its vanishing would force the two unit-weight vectors to agree up to sign by equality in the triangle inequality. These cases give rank two, excluding a double identity throughout this prime family. The replay still checks forced zero or repeated absolute projections if given a double identity in a degenerate control.

## Exact replay range

For each fixed generator, enumerate all four mixed positions, four allowed mixed indices and all extreme indices. Normalize the first \(q\) sign by replacing \(Q\) with its conjugate if necessary. Delete only repeated pairs `(t, q sign)`, which give equal absolute offsets. This leaves 384 choices. Eight projection sign vectors per choice suffice up to reversal of every projection. Gaussian unit associates leave the squared coefficients unchanged, and conjugation of \(P\) is absorbed by reversal of all its indices.

| Generator \(P\) | \(p\) | \(p^3\) | Quadratics | Rational directions |
| --- | ---: | ---: | ---: | ---: |
| \(17+8i\) | 353 | 43,986,977 | 3,072 | 0 |
| \(19+10i\) | 461 | 97,972,181 | 3,072 | 0 |
| \(21+10i\) | 541 | 158,340,421 | 3,072 | 0 |
| \(338+5i\) | 114,269 | 1,492,056,538,927,109 | 3,072 | 0 |

The last generator is the first with prime norm and opposite coordinate parity in lexicographic order over \(337\le\Re P\le345\), \(1\le\Im P\le18\). Every potential center root for this generator exceeds \(10^{15}\) before either free prime is included. All 12,288 determinant tests finished with no rational direction, so the search incurred neither a degree drop nor an identically zero form. [Search log](../evidence/WitnessCubedTwoFreeSearch.log)

## Symbolic factorization and infinite exclusions

For \(P=m+in\), set \(s=2mn/(m^2-n^2)\). The coefficients are proportional to \((1+is)^t(1-is)^{6-t}\) by the same nonzero real scale \((m^2-n^2)^6\). Factoring the resulting discriminants in \(\mathbf Z[s]\) gives 72 distinct polynomials and 72 polynomial square classes, with core degrees 12 to 24. This restricts further global work to the square-value conditions on those cores at admissible \(s\). [Factorization log](../evidence/WitnessCubedTwoFreeFactor.log)

When the only mixed index is 1 or 5 on an edge, Lean excludes every generator \(P\) with vertical fourth power modulo 7 and all three generators nonzero modulo 7. The three extreme coefficients are vertical and the single mixed coefficient is horizontal. The remaining fourth powers are axial, with conjugation preserving the choice of axis. The four projected offsets therefore have three equal nonzero magnitudes up to sign and one zero, or one nonzero and three zeros. Neither pattern fits both edge equations when the exceptional position is an edge. For example \(P\equiv17+8i\pmod7\) works for the residue condition. The theorem covers the physical indices before conjugation of columns. [Lean theorem](../lean/MagicSquareResearch/WitnessCubedTwoFree.lean) · [Axiom audit](../evidence/WitnessCubedTwoFreeLean.log)

A separate exact replay covers all layouts for \(P\equiv17+8i\pmod{23{,}586{,}691}\). For each determinant at that representative it finds a nonzero nonsquare discriminant modulo one of \(103,83,31,89\). The same test applies to every generator congruent in both coordinates modulo their product, since the determinant coefficients are integer polynomials in the two coordinates. This is a finite integer replay and a congruence argument. [Residue cover](../evidence/WitnessCubedTwoFreeResidues.log)

## Controls

Use \(P=2+i\), \(Q=2-i\), \(R=2+i\), indices \((3,4,2,0)\) and \(q\) signs \((+,+,-,-)\). The first form has two rational directions. From \((7:24)\) the two steps recover \(Q^4=-7-24i\) and \(R^4=-7+24i\). The nine positive roots are

```text
3125  625 4375
4375 3125  625
 625 4375 3125
```

The eight lines of squares sum to 29,296,875. The three norms share the prime 5 and the grid has three distinct values. The control demonstrates both exact fourth-power recoveries and the square and sum checks. A synthetic coefficient control with one identically zero form tests the swap and the remaining unit direction. A unit-cubed-generator control makes both forms identically zero and the linear collision test detects forced repetition. [Controls](../evidence/WitnessCubedTwoFreeControl.log)
