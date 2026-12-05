# The two ECE classes with different exceptional edges

For the primitive $3\times3$ magic-square-of-squares problem, neither of the following canonical weighted matrices can realize the four physical offsets, at any prime sizes. Together with the two ECE exclusions in [the earlier note](ThreePrimeResidual.md), this accounts for all four ECE entries of Schwarz's residual table. The workshop attribution is Kacper / i-kacba for `MagicSquares.exists_magic_square_squares`.

| Schwarz class | $p$ weights | $q$ weights | $r$ weights | Bound from the corner at $q$ |
|---|---|---|---|---|
| `I2:0000/*001/010*` | $(-2,-2,-1,-2)$ | $(0,-1,-1,1)$ | $(-1,1,-1,0)$ | $q^4\le 2pr^2$ |
| `I2:0000/*011/011*` | $(-2,-2,-1,-2)$ | $(0,-1,1,1)$ | $(-1,1,1,0)$ | $q^4\le 2pr$ |

Here $e=p^2qr$ is the **root** of the center entry. The primes are distinct. Columns 0 and 1 are corners and columns 2 and 3 are edges. Primitivity and square-valued entries imply that every center prime is 1 modulo 4. The grid theorem derives this property and allows either order within each pair of corners or edges.

## The simultaneous local comparisons

Take Gaussian generators $a,b,c$ of norms $p,q,r$. In a column of weight $j$ at a generator $z$ with block exponent $k$, the factor of the column root $w$ is $z^{k+j}\bar z^{k-j}$. Its signed offset is $\operatorname{Im}(w^2)$. In the split component $f$ modulo $s^2$ at a center prime $s$, write $D_j=f(w_j)^2-f(\bar w_j)^2=2f(i)\operatorname{Im}(w_j^2)$. For the generator $z$ of norm $s$, choose $f(z)^2=0$ and $f(\bar z)$ a unit. The images of both conjugates at the other primes are units. Schwarz gives this weighted Gaussian model, the two physical equations, and exceptional-edge height comparisons. [Weighted model, §1](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/rigidity.md) · [Exceptional edges, §3](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md)

At $q^2$ the balanced corner gives $D_0=0$. Each edge is a signed sum or difference of the two corners, so $D_1=\pm D_2$ and $D_1=\pm D_3$. The choice of comparison matters because it changes the degree of the resulting Gaussian integer. The monomials below omit $f$ and individual signs.

- For `*001/010*`, compare corner 1 and edge 2. Their surviving terms are $\bar a^8\bar b^4 c^4$ and $a^2\bar a^6\bar b^4\bar c^4$. Cancelling $\bar a^6\bar b^4$ gives $H^2=\pm\bar H^2$ for $H=a\bar c^2$.
- For `*011/011*`, compare edges 3 and 2 through corner 1. Their surviving terms are $a^8\bar b^4c^2\bar c^2$ and $a^6\bar a^2\bar b^4\bar c^4$. Cancelling $a^6\bar b^4\bar c^2$ gives $H^2=\pm\bar H^2$ for $H=ac$.

At $p^2$, edge 2 vanishes. At $r^2$, edge 3 vanishes. In either case the two corners agree up to sign. Their comparison gives $H=b\bar c^2$ at $p$ and $H=a^4b$ at $r$, with the same relation $H^2=\pm\bar H^2$ in the corresponding component. These two comparisons are proved from the displayed matrices.

Write $H=x+iy$. At $s=p,q,r$, the relation forces $s^2$ to divide $x^2-y^2$ or $2xy$. Since $s$ is odd and $s\nmid N(H)$, it divides at most one member of each factor pair $(x-y,x+y)$ and $(x,y)$. Hence $s^2$ divides one of $x-y,x+y,x,y$. Each candidate is nonzero. Indeed, at the other prime occurring as a single generator in $H$, its square vanishes in a split component and its conjugate square is a unit. Consequently neither coordinate of $H^2$ vanishes as an integer. The selected factor has squared absolute value at most $2N(H)$, giving $s^4\le 2N(H)$. This proves all three necessary inequalities from the layout.

## Height contradiction

Put $M=\max(p,q)$. The local comparisons give
$$
p^4\le 2qr^2,\qquad q^4\le 2pr^2,\qquad r^4\le 2qp^4.
$$
The second class gives the stronger middle bound $2pr$. For either class, $M^4\le2Mr^2$ and $r^4\le2M^5$. Thus $M^8\le4M^2r^4\le8M^7$. Since $M>0$, both $p$ and $q$ are at most 8. They are distinct primes congruent to 1 modulo 4, and 5 is the only such prime in this interval.

## Kernel scope and remaining classes

`Other.necessary_heights` states the inequalities for any signed layout with the specified three norms and distinct odd prime labels. `Other.max_le_eight` is the purely numerical implication. `Other.primitive_grid_avoids_other_ece` proves that neither matrix realizes the corner and edge pairs in an actual primitive positive-square grid. `Other.primitive_grid_avoids_all_ece` also includes the two previously excluded ECE matrices. The namespace prefix is `ThreePrimeResidual`. The grid theorems use no externally assumed local comparisons, height thresholds, or exhaustive prime searches. [Local comparisons](../lean/MagicSquareResearch/ThreePrimeResidualOtherPhase.lean) · [Height bounds and contradiction](../lean/MagicSquareResearch/ThreePrimeResidualOther.lean) · [Canonical matrices and grid theorem](../lean/MagicSquareResearch/ThreePrimeResidualOtherGrid.lean)

Within Schwarz's sixteen, the four ECE exclusions here and in the preceding note combine with the six MagicNumbers CFF/EFF/EEE exclusions. The six remaining rows under these results are the two EFC and four EFE rows in the [original inventory](ThreePrimeResidual.md). For the entire $p^2qr$ pattern this count still depends on Schwarz's other 118 eliminations. MagicNumbers' audit explicitly distinguishes its independent 134-class census from the full arithmetic filter. The pinned revisions are Schwarz `d35c18fd28ed6606e3d0c26c833c2fc2f8c73491` and MagicNumbers `28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5`. [Schwarz class table](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/class_table.h) · [MagicNumbers audit](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Faudit%2FSTATUS.md)

The local, height and grid modules were checked with Lean 4.33.1 on the verification machine. The final axiom list is `propext`, `Classical.choice`, `Quot.sound`. The supplementary manifest covers these sources and logs together with the preceding proof manifest. [Grid audit](../evidence/logs/ThreePrimeResidualOtherGrid.log) · [SHA-256 manifest](../evidence/logs/ThreePrimeResidualOtherSHA256.txt)

