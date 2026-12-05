# Six earlier MagicNumbers rows

This workshop proves the six MagicNumbers exclusions in the sixteen-row residual list for center root $e=p^2qr$. The named words use `Audit.namedWord`, and the grid statement uses `Physical.Fits`. The fit compares both corners and both edges up to independent order and sign. Gaussian generators are arbitrary with the stated norms. Attribution is Kacper / i-kacba for `MagicSquares.exists_magic_square_squares`.

| Name | Role | Pinned proof |
| --- | --- | --- |
| `I0:0000/0011/0101` | CFF | Crossed pairs $(0,3)\mid(1,2)$ |
| `I0:0000/0101/0110` | CFF | Like pairs, corner mean $3\theta$ |
| `I2:0000/0011/0101` | EFF | Crossed pairs $(2,1)\mid(0,3)$ |
| `I2:0000/0101/0110` | EFF | Like pairs, corner mean $4\theta$ |
| `I2:0000/010*/011*` | EEE | Pair product is the square of edge three |
| `I2:0000/01*0/01*1` | EEE | Pair product is the fourth power of edge two |

## Pinned proof and grid hypotheses

The paired-phase theorem assumes four squares in the norm-one torus over $\mathbb Q(i)$. All four imaginary magnitudes are nonzero and pairwise distinct. With corners $C_0,C_1$ and edges $E_2,E_3$, the edge magnitudes are the unordered sum and absolute difference of the corner magnitudes. The obstruction forbids $A^4=\pm B^3$ for any partition into two pair products and also permits independent conjugations. The normalized words here are $U_j=(w_j/e)^2$. Their norms, normalized imaginary parts, edge condition and distinctness come from the named words and the distinct grid. The four index maps give $A=R^6,B=R^8$ for $R=\bar a/a$. In particular the specialization uses the positive sign and the identity choice of individual conjugations. [Pinned paired theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fpaired-phase%2FTHEOREM.md)

The pinned paired result uses exact pair conics and the 32 sign, edge-order and mean-assignment branches. The CFF like-pair quotient uses cubic-field descent on $Y^2=X^3-16X-16$. The EFF like-pair quotient uses a genus-two rank bound and Chabauty with square constraints. Crossed branches use genus-three and genus-four Chabauty, with certified 2-Selmer bounds and independently checked local arithmetic. These results address the full rational torus. The argument below exploits the narrower actual denominator of the named $p^2qr$ words.

The EEE source assumes norm-one $U,V,W\in\mathbb Q(i)$, $\operatorname{Im}W\ne0$ and $UV=W^2$ or $UV=W^4$. It rules out either $|\operatorname{Im}W|=|\operatorname{Im}U\pm\operatorname{Im}V|$. It uses complete rank-zero computations on $Y^2=X^3+aX^2+bX$ for $(a,b)=(17,16),(-17,64),(3,-4)$, with the explicit two-isogeny descent classes. The fourth-power row also meets the upper-half theorem, which assumes a primitive distinct positive-square grid with center root $p^kq^br^c$, an opposite pair both divisible by $q^br^c$, and minimum $p$-valuation in that pair at least $\lceil k/2\rceil$. Here this pair is edge two, $k=2$, and the minimum is one. [Pinned EEE theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fphase-obstruction%2FPROOF.md) · [Upper-half theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fstructural-advance-20260910%2FUPPER_HALF_THEOREM.md)

## Direct EEE exclusions

The integer signed layout uses $D_2=\epsilon(D_0+\delta D_1)$ and $D_3=\eta(D_0-\delta D_1)$ with all three signs squaring to one. In the square row the $p^2$ component has vector $(1,(XY)^4,0,(XY)^2)$, where $X=b/\bar b$ and $Y=c/\bar c$ in that component. It implies $4=-\delta$ modulo $p^2$. The primitive grid supplies $p\equiv1\pmod4$, so $p^2$ divides neither $3$ nor $5$.

In the fourth-power row, the $p^2$ vector is $(1,(XY)^4,0,Y^4)$. At both $q^2$ and $r^2$, edge two vanishes and the corner ratio is $-U^8$ for $U=a/\bar a$. Thus $U^8=\delta$ in both components. For $\delta=-1$, $q^2r^2\mid\Re(a^8)$ gives $qr\le p^2$ while $(XY)^4=1$ gives $p^4\le2qr$. For $\delta=+1$, the fourth-axis bound on $a^2$ gives $q^4,r^4\le2p^2$. The primitive-grid balance $p^4<3(qr)^2$ is incompatible with these two bounds.

## Prime-square denominator for CFF/EFF

Put $P=p^2$ and $W=\Re(a^4)$. The cosine parameter is $w=\Re(R^2)=W/P$, with $|W|\le P$ and $p\nmid W$. For two unit points $z,t$ the conic is $d^2+e^2+2x de=1-x^2$, with $d=\Im z,e=\Im t,x=\Re(zt)$. The mean cosines are $T_3(w),T_4(w)$, where $T_3=4w^3-3w$ and $T_4=8w^4-8w^2+1$. The edge signs in a like pairing exchange the two corner coordinates in the edge conic, which leaves the corner conic unchanged. The homogeneous discriminant identity yields that $4x^2-(1-y^2)$ is square with corner cosine $x$ and edge cosine $y$.

For crossed pairs the signed cosines are $x'=\eta x$ and $y'=\epsilon\delta y$. The discriminant bracket is $(1+x')(1+y')(2-x'-y')^2+(2(1-x'^2)-1+y')(2(1-y'^2)-1+x')$. Its symmetry permits either mean assignment. The sign on $T_3$ reflects $w$, while the sign on $T_4$ selects the octic or sextic factor. After reflection their respective square prefactors are $8w^2(1-w^2)(1-T_3(w))$ and $2w^2(1-2w^2)^2(1-T_3(w))$. Nonzero Gaussian coordinates and the rational half-angles justify all square-factor cancellations.

For each quotient square, clear the denominator to an integer square $H^2$. The polynomial part of the square root at infinity gives an integer $G$. Then $p^n\mid(H-G)(H+G)$, and $p\nmid2G$ makes only one factor divisible by $p$. Once $|H|+|G|<p^n$, this forces $H^2=G^2$. The explicit nonzero remainder gives the contradiction.

| Quotient | Integer $G$ | Remainder $H^2-G^2$ |
| --- | --- | --- |
| CFF like | $4W^3-2WP^2$ | $P^4(5P^2-8W^2)$ |
| EFF like, $H=128P^4h$ | $2048W^4-1984W^2P^2+223P^4$ | $P^6(-16256W^2-577P^2)$ |
| Crossed sextic | $8W^3-12W^2P-16WP^2-3P^3$ | $P^4(-320W^2-240WP+32P^2)$ |
| Crossed octic | $8W^4+12W^3P-16W^2P^2+3WP^3-14P^4$ | $P^5(624W^3-512W^2P+48WP^2-184P^3)$ |

The like height bounds are $11P^3$ and $543P^4$. The crossed bounds $69P^3,87P^4$ suffice for $p\ge13$. The possible smaller $p$ is $5$, with $P=25$ and $W=\pm7$ after reflection. The exact four homogeneous values lie strictly between consecutive squares.

| Quotient | $W$ | Value | Adjacent squares |
| --- | ---: | ---: | ---: |
| Sextic | $-7$ | 18126023761 | 18125775424 and 18126044689 |
| Sextic | $7$ | 1878676561 | 1878615649 and 1878702336 |
| Octic | $-7$ | 2242014526489 | 2242012102225 and 2242015096896 |
| Octic | $7$ | 283525164289 | 283524300900 and 283525365841 |

## Checked interface

`ThreePrimeMagicNumbersSix.lean` packages all six unconditional exclusions in `ThreePrimeResidual.MagicNumbers.primitive_grid_avoids_six`. Its hypotheses are membership in the six names, distinct primes with center root $p^2qr$, a primitive grid of nine distinct positive squares, the three Gaussian norms, and `Physical.Fits` for the actual `Audit.namedWord`. The grid derives the split-prime and balance facts. The proof uses the checked local EEE and prime-square denominator modules and no external rational-point premise. `ThreePrimeMagicNumbersPairedGrid.lean` also records the exact specialization of the original paired theorem as an independent conditional interface.

## Source pins

Schwarz revision `d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`. MagicNumbers bundle revision `28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5`, SHA-256 `85087011c024dfab85425c968b1ee9397da1bd88204a325ec5d6f17e2ddc4184`. The pinned theorem and EEE proof have respective source hashes `303f67631faa94f126fc40e46858910da1667282aca8b00a495b7bd707fa5ae5` and `aa617daa13f853881a0d4bbe52b172a2f465f9dd9bb126bd989f3adf0323fa08`. [Schwarz archive](https://github.com/uwe-schwarz/magic-squares-of-squares/tree/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491) · [MagicNumbers bundle](https://labs.ofertiber.com/magic-square/research-data.json)

