# Both EFC classes at center root \(e=p^2qr\)

Neither EFC matrix in Schwarz's sixteen residual classes can realize the four physical offsets of a primitive magic square of positive squares, for any distinct primes \(p,q,r\). Here \(e^2\) is the central entry. The workshop attribution is Kacper / i-kacba for `MagicSquares.exists_magic_square_squares`.

| Class | \(p\) row | \(q\) row | \(r\) row | Comparison at \(r\) |
|---|---|---|---|---|
| `I2:0000/0101/*001` | \((-2,-2,-1,-2)\) | \((-1,1,-1,1)\) | \((0,-1,-1,1)\) | edges 2 and 3 |
| `I2:0000/0101/*011` | \((-2,-2,-1,-2)\) | \((-1,1,-1,1)\) | \((0,-1,1,1)\) | edge 2 and corner 1 |

## Two simultaneous necessary conditions

Choose oriented Gaussian generators \(a,b,c\) of norms \(p,q,r\). For a weight \(j\) in a block \(z\) of exponent \(k\), its column factor is \(z^{k+j}\bar z^{k-j}\). Write \(w_j\) for the product of the three column factors and \(\delta_j=\operatorname{Im}(w_j^2)\). The first two columns are corners and the last two are edges. Up to signs and edge order, the edges are the sum and difference of the two corners. The grid theorem allows both orders within each pair. The preceding workshop note records the weighted parametrization and source inventory. [Inventory](ThreePrimeResidual.md) · [Schwarz's canonical table, lines 134–135](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/class_table.h#L134-L135)

At an exceptional prime \(s\) use the split component modulo \(s^2\) on which the square of its oriented generator vanishes. The conjugate generator and the other prime blocks are units there. The reduced difference \(D_j=w_j^2-\bar w_j^2\) is \(2i\delta_j\) in this component. Two comparisons eliminate \(b\).

- At \(p^2\), the intermediate edge gives \(D_2=0\). One equation equates the corners up to sign and the other gives \(D_3=\pm2D_1\), in either edge order. Cancel the common unit \(\bar a^8b^4\) between columns 3 and 1. This gives \(c^4=\pm2\bar c^4\) in the \(p\)-component.
- At \(r^2\), the balanced corner gives \(D_0=0\). Both edges equal corner 1 up to sign. In `*001` compare columns 3 and 2, cancelling \(a^2\bar b^4\bar c^4\). In `*011` compare columns 2 and 1, cancelling \(\bar a^2 b^4\bar c^4\). In both cases \(a^6=\pm\bar a^6\) in the \(r\)-component.

These two forced comparisons are Schwarz's \(S_4(p,r)\) and \(A_6(r,p)\), up to signs and conjugation. His §9 factors the sixth-power coordinates and obtains \(r^2<3p\). His §10, equation (32), obtains \(1201p^2<9r^4\) from a congruence sieve and a simultaneous-square obstruction. Consequently \(1201p^2<81p^2\), a contradiction. Both inequalities belong to Schwarz. The class-specific step is matching them simultaneously to both signed layouts. The pinned table marks both rows as residual. This conclusion requires neither a height cutoff nor a determination of rational points on a curve. [Schwarz, equations (15), (32) and the §9 refinement](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md) · [Local comparisons](../lean/MagicSquareResearch/ThreePrimeResidualEFCPhase.lean)

## Independent kernel proof and effective bound

The kernel proof uses the elementary bound \(r^2\le3p\). In \(a=x+iy\), the real and imaginary coordinates of \(a^6\) factor as
\[
(x-y)(x+y)(x^2-4xy+y^2)(x^2+4xy+y^2),\qquad
2xy(x^2-3y^2)(3x^2-y^2).
\]
The axis relation makes \(r^2\) divide one of the two nonzero coordinates. If \(r^2>3p\), the linear factors are too small even for \(r\), and each quadratic factor has magnitude at most \(3p\). The two quadratic factors in the selected coordinate cannot both be divisible by \(r\), as subtraction would force \(r\mid8xy\) or \(r\mid8y^2\). This proves the bound. [Axis estimate](../lean/MagicSquareResearch/ThreePrimeResidualEFCAxis.lean)

Set \(K=c^4\pm2\bar c^4\) using the \(p\)-component sign. Vanishing at that component gives an integral Gaussian quotient \(K=a^2 L\). Since \(0<N(K)\le9r^4\), the axis estimate gives \(1\le N(L)\le81\). At the \(r\)-component \(K=\pm2\bar K\). Cubing and cancelling the units \(a^6=\pm\bar a^6\) gives \(L^3=\pm8\bar L^3\). In particular
\[
r^2\mid N(L^3\pm8\bar L^3),\qquad 0<N(L^3\pm8\bar L^3)\le81 N(L)^3.
\]
Thus \(r\le6561\) even before factoring any endpoint integers. [Gaussian division and coupling](../lean/MagicSquareResearch/ThreePrimeResidualEFCQuotient.lean)

For the sharper bound, write \(L=u+iv\) with \(|u|,|v|\le9\). Writing \(L^3=A+iB\), the two possible norms are \(81A^2+49B^2\) and \(49A^2+81B^2\). The finite certificate checks that for every \(0<u^2+v^2\le81\) both divide a single integer \(M\), and every prime occurring to exponent at least two in \(M\) is at most 13. Hence \(r\le13\). Primitivity gives \(r\equiv1\bmod4\), leaving \(5,13\). For \(c=x+iy\) we therefore have \(|x|,|y|\le3\). The possible skew norms \(N(c^4\pm2\bar c^4)\) are \(1017,5233\) for \(r=5\) and \(141849,143761\) for \(r=13\). Each fails \(N(K)=p^2 t\) for every \(1\le t\le81\), even allowing arbitrary natural \(p\). This is an exhaustion of a proved necessary condition, uniform in all three prime parameters. The independent proof does not invoke Schwarz's simultaneous-square lemma or the bound 1201. [Finite certificate](../lean/MagicSquareResearch/ThreePrimeResidualEFCFinite.lean) · [Grid theorem](../lean/MagicSquareResearch/ThreePrimeResidualEFC.lean)

## Published curve models

Schwarz's §4 reports genera \(89,105\) for `*001` and \(98,89\) for `*011`. The pinned genus script uses the polynomials of `torus_curve.py`. For \(\rho_s=(1+it_s)/(1-it_s)\), put \(\prod_s\rho_s^{2j_{sc}}=N_c/D_c\). The physical imaginary part is \(\operatorname{Im}(N_c\bar D_c)/|D_c|^2\), with \(|D_c|^2=\prod_s(1+t_s^2)^{2|j_{sc}|}\). Lines 123–128 combine the numerators directly. To clear a common denominator for these two EFC matrices, column 0 needs the multiplier \((1+t_3^2)^2\) and column 2 needs \((1+t_1^2)^2\). Columns 1 and 3 already have the full denominator. [Reported genera](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/coupled-curves.md) · [Source polynomials](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/torus_curve.py#L120-L129) · [Genus input](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/curve_genus2.py#L109-L113)

At \((t_1,t_2,t_3)=(1,0,1/2)\), the actual imaginary parts are \((0,-24,24,24)/25\) and \((0,-24,-24,24)/25\), respectively. With unswapped edges and sign tuples \((1,-1,1)\) and \((1,1,1)\) the physical residuals are \((0,0)\), while the pinned script returns \((18,0)\) for both. The control is degenerate and does not have three distinct prime norms. It falsifies equality of the rational zero sets as stated. Transferring the reported genera to the corrected physical system would require a separate argument. It plays no role in either exclusion above. [Reproducible source control](../evidence/ThreePrimeResidualEFCSources.py) · [Control output](../evidence/logs/ThreePrimeResidualEFCSources.log)

## Scope and reproducibility

Under the six MagicNumbers CFF/EFF/EEE exclusions and the four preceding ECE exclusions, these two EFC results leave four EFE rows *within the original sixteen*. Extending this count to every \(p^2qr\) center also uses Schwarz's other 118 eliminations. MagicNumbers' independent audit checks the 134-class census and records the limits of its arithmetic audit. Its pinned bundle revision is `28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5`. The Schwarz pin for all comparisons and the curve control is `d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`. [Earlier exclusions](ThreePrimeResidualOther.md) · [Source and bundle pins](ThreePrimeResidual.md) · [MagicNumbers audit](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Faudit%2FSTATUS.md)

The final theorem is `ThreePrimeResidual.EFC.primitive_grid_avoids_efc`. The verification machine audit records Lean 4.33.1, the conjecture and Mathlib pins, and the final axiom list. The SHA-256 manifest covers the proof modules, source control, note, logs and earlier dependency manifest on both workshop hosts. [Final verification](../evidence/logs/ThreePrimeResidualEFC.log) · [Versions](../evidence/logs/ThreePrimeResidualEFCVersion.log) · [Manifest](../evidence/logs/ThreePrimeResidualEFCSHA256.txt)
