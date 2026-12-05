# Two weighted classes for a three-prime center root

For the primitive nine-distinct-positive-squares problem, let the center entry be $e^2$ with $e=p^2qr$ and distinct primes $p,q,r$. Two of Schwarz's four residual ECE orbits have no realization, at any height. They are `I2:0000/*001/01*1` and `I2:0000/*011/01*1`. The theorem `ThreePrimeResidual.excluded_weighted_classes` checks both physical edge orders, every sign of the four offsets, and arbitrary choices of Gaussian generators. Within the published list of sixteen this leaves eight configurations after incorporating the earlier MagicNumbers results. Attribution for this workshop is Kacper / i-kacba, for `MagicSquares.exists_magic_square_squares`.

## Classification and priority

Schwarz quotients by independent row and column orientations, the exchange of the two exponent-one primes, and exchanges within the pair of corners or within the pair of edges. From 134 necessary weighted classes his arithmetic filters exclude 118. MagicNumbers independently reconstructed the 134 and verified membership of every reported residual matrix. Its audit repaired the row ordering in the earlier balanced/extreme argument and expressly leaves the full 118-class cone and strengthened arithmetic certificates unaudited. The count of eight for the entire pattern depends on this external classification and the previous exclusions. Our two exclusions are independent of all those results. [Schwarz, §§1–3 and 13](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md) · [MagicNumbers audit](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Faudit%2FSTATUS.md)

The table follows Schwarz's generated class table in source order. The three roles correspond to $p,q,r$. C and E indicate an exceptional corner or edge, F an all-extreme row. The columns are corner 0, corner 1, edge 2, edge 3. The first row is `(-1,-2,-2,-2)` for I0 and `(-2,-2,-1,-2)` for I2. On the other two rows `0` means −1, `1` means +1 and `*` means 0. [Canonical table](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/class_table.h)

| Canonical weight class | Role | Disposition in the cited results and this proof |
|---|---|---|
| `I0:0000/0011/0101` | CFF | MagicNumbers paired-phase theorem |
| `I0:0000/0101/0110` | CFF | MagicNumbers paired-phase theorem |
| `I2:0000/*001/01*1` | ECE | Excluded here, $t=\mathrm{false}$ |
| `I2:0000/*001/010*` | ECE | Open |
| `I2:0000/*011/01*1` | ECE | Excluded here, $t=\mathrm{true}$ |
| `I2:0000/*011/011*` | ECE | Open |
| `I2:0000/0011/01*0` | EFE | Open |
| `I2:0000/0011/010*` | EFE | Open |
| `I2:0000/0011/0101` | EFF | MagicNumbers paired-phase theorem |
| `I2:0000/01*0/01*1` | EEE | MagicNumbers phase obstruction, fourth power, also its upper-half theorem |
| `I2:0000/010*/011*` | EEE | MagicNumbers phase obstruction, square |
| `I2:0000/0101/*001` | EFC | Open |
| `I2:0000/0101/*011` | EFC | Open |
| `I2:0000/0101/00*1` | EFE | Open |
| `I2:0000/0101/01*0` | EFE | Open |
| `I2:0000/0101/0110` | EFF | MagicNumbers paired-phase theorem |

The MagicNumbers paired-phase theorem forbids $(U_aU_b)^4=\pm(U_cU_d)^3$ for the signed squared unit-circle directions of a physical square. Its halfway-valuation theorem includes arbitrary positive exponent depths when both complementary blocks are extreme. Its separate EEE obstruction forbids a signed sum or difference of two imaginary parts from having the magnitude of the third when $UV=W^2$ or $UV=W^4$. The later cubic obstruction treats $UV=\pm W^3$. Testing the signed exponent vectors against these relations gives four paired-phase matches, two EEE matches, and no cubic match in the sixteen. The upper-half theorem requires one opposite pair divisible by the entire complementary block, with both roots having at least half the distinguished valuation. For the selected ECE matrices the exceptional $q$ and $r$ pairs differ. [Paired phase](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fpaired-phase%2FTHEOREM.md) · [Halfway class](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2FREADME.md) · [EEE phase theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fphase-obstruction%2FPROOF.md) · [Cubic theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fvaluation-complement-20260909%2FTHEOREM.md) · [Upper-half theorem](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fstructural-advance-20260910%2FUPPER_HALF_THEOREM.md)

I selected the first listed ECE orbit because Schwarz found no rigid auxiliary prime through 997 for any ECE or EFC orbit, and his verified genus-finiteness calculations cover EFC and EFE while leaving ECE unresolved. The third ECE orbit in the table has the same decisive product identity. Schwarz already supplied the weighted Gaussian formula, the exact coupled layout, the reduction at exceptional center primes, and the general edge-height inequality. The extra step here multiplies the two surviving edge comparisons at the *corner-exceptional center prime* $q$. In these two matrices all $r$-factors cancel and only a fourth power of the generator above $p$ survives. The proof uses no center scan or assumption about the 997 auxiliary primes. [Schwarz, coupled model and rigidity](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/rigidity.md) · [Schwarz, coupled curves](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/coupled-p2qr-scan/coupled-curves.md) · [Schwarz, exceptional-prime and height arguments](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md)

## Proof

Write $a,b,c\in\mathbb Z[i]$ for generators of norms $p,q,r$, and use a bar for conjugation. In column $j$, the factor from a prime $z$ with block exponent $k$ and weight $m$ is $z^{k+m}\bar z^{k-m}$. The product $w_j$ has norm $e^2$. Its signed offset $d_j=\operatorname{Im}(w_j^2)$ gives the two squares $e^2\pm d_j=(\operatorname{Re}w_j\pm\operatorname{Im}w_j)^2$. Gaussian units and conjugation change at most the offset sign. The two physical equations say that the unordered absolute edge offsets are the sum and the absolute difference of the absolute corner offsets.

The $p$- and $r$-rows are $(-2,-2,-1,-2)$ and $(-1,1,0,1)$. The $q$-row is $(0,-1,\mp1,1)$. Choose the split evaluation $f:\mathbb Z[i]\to\mathbb Z/q^2\mathbb Z$ with $f(b)^2=0$ and $f(\bar b)$ a unit. The images of $a,\bar a,c,\bar c$ are units. In this component $D_j=f(w_j)^2-f(\bar w_j)^2=2f(i)d_j$. The balanced corner has $D_0=0$. The two layout equations give $D_1=\pm D_2=\pm D_3$ and hence $D_1D_3=\pm D_2^2$.

Suppress $f$ in the following monomials. Up to individual signs, $D_1=\bar a^8\bar b^4c^4$ and $D_3=a^8\bar b^4\bar c^4$. The two possibilities for $D_2$ are $a^2\bar a^6\bar b^4(c\bar c)^2$ and $a^6\bar a^2\bar b^4(c\bar c)^2$. Cancelling units in the product identity gives $a^4=\pm\bar a^4$. Thus $q^2$ divides an integer coordinate of $a^4$. Both coordinates are nonzero because in the split component above $p$, $a^4$ vanishes and its conjugate is a unit. Each coordinate has absolute value at most $p^2$, giving $q\le p$.

At the exceptional edge, $D_2=0$ in the respective components modulo $p^2$ and $r^2$. The two corner offsets therefore agree up to sign. Their surviving terms give $H^2=\pm\bar H^2$ for $H=b\bar c^2$ at $p$, and for $H=a^4b$ at $r$. For $s=p,r$, the prime $s\nmid N(H)$. Write $H=x+iy$. Divisibility of $x^2-y^2$ or $2xy$ by $s^2$ forces $s^2$ to divide one of $x-y,x+y,x,y$, since $s$ is odd and cannot divide both factors. Each candidate is nonzero, verified in the $q$-component where $H^2$ vanishes and its conjugate is a unit. Squaring the resulting absolute-value bound gives $s^4\le 2N(H)$. In particular

$$
p^4\le 2qr^2,\qquad r^4\le 2p^4q.
$$

Squaring the first inequality and applying the second yields $p^4\le8q^3$. With $q\le p$ this gives $q\le p\le8$. The only prime congruent to 1 modulo 4 in that range is 5, contradicting $p\ne q$. This last bound follows from the equations and holds for arbitrary input sizes.

## Verification and source pins

`ThreePrimeResidualWeights.lean` checks the two matrices against the formula $z^{k+j}\bar z^{k-j}$ and states the unordered absolute-edge theorem. The hypotheses are primality, pairwise distinctness, $p\equiv q\equiv1\pmod4$, $r$ odd, and the three displayed Gaussian norms. In `ThreePrimeResidualGrid.lean`, `primitive_grid_avoids_ece` derives all modular conditions from the existing primitive-grid theorem. For any primitive positive-square grid with center root $p^2qr$, the Gaussian offsets cannot match its two corner and two edge offsets even after exchanging the two corners or the two edges. Pairwise distinctness of the cells is unnecessary for this corollary. The proof from these explicit matrices uses only Lean and Mathlib. The classification of all primitive grids into the 134 candidates, the external 118 exclusions, and the six MagicNumbers exclusions are literature inputs to the overall count. The other eight rows in the table and the general existence question remain open in these sources.

The checked dependency order is `ThreePrimeResidualSplit`, `ThreePrimeResidualLayout`, `ThreePrimeResidualPhase`, `ThreePrimeResidualHeight`, `ThreePrimeResidual`, `ThreePrimeResidualWeights`, `ThreePrimeResidualGrid`. The theorem audit reports `propext`, `Classical.choice`, and `Quot.sound`. The shared slot on the verification machine used Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Module logs and the two-host digest manifest are under `logs/ThreePrimeResidual*`.

Schwarz's source pin is `d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`. The MagicNumbers public bundle identifies revision `28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5`, generated 2026-10-04 at 06:29:14 UTC, SHA-256 `85087011c024dfab85425c968b1ee9397da1bd88204a325ec5d6f17e2ddc4184`. `ThreePrimeResidualSources.py` reads these pinned inputs, checks the finite list and phase matches, and records the relevant document hashes. [Schwarz archive at the pin](https://github.com/uwe-schwarz/magic-squares-of-squares/tree/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491) · [MagicNumbers public bundle](https://labs.ofertiber.com/magic-square/research-data.json)

