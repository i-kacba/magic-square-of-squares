# Rarity of the four opposite square pairs

The sampling unit is one positive, distinct geometry satisfying the primitive gcd condition at a square center, up to the eight board symmetries. The center root runs over integers supported on primes congruent to one modulo four. At every other center the actual and modeled full counts are defined to be zero. The height $e$ is the root of the center. For the largest root $Z$ the conversion is $e<Z<\sqrt2\,e$. Section “How rare are the four opposite pairs?” contains the proofs and numerical certificate. [Manuscript](../paper/Manuscript.pdf) · [Calculation](../research/RarityModel.py) · [Checked output](../evidence/logs/RarityModel.log)

## Quantities for the actual integers

Write $M=(e^2-1)/24$ and $A=\mathcal D(e)/24$. The four positive slot indices are $x,y,y-x,y+x$, with $x<y$, $x+y\le M$ and $y\ne2x$. Primitivity removes pairs with $p^2\mid x,y$ for any $p\mid e$. For a fixed $d\in A$ remove $d$ from $A$, together with vertices divisible by $p^2$ for the primes $p\mid e$ with $p^2\mid d$. Connect $z$ to $z+d$ whenever both vertices remain. The full count at $e$ is exactly the total number of two consecutive edges across these graphs. This follows by setting $x=d$, $y=z+d$. A path component with $b$ edges contributes $\max(0,b-1)$ boards. The assertion that each graph is a matching would suffice for nonexistence and allows individual hourglasses.

Modulo 19 the normalized full slots are in $T=\{0,\pm3,\pm4\}$. With the two corner residues uniform in $T$, each of the sum and difference tests has 13 successes in 25 cases and their intersection has nine. With both corner residues nonzero each margin has four in 16 and their intersection is empty. All noncentral entries of a full pair are units here, so these proportions also describe the corresponding conditional Haar measures on the 19-adic integers. The sign of the covariance depends on the conditioning.

For an actual center classify its $k=|A|$ full slots by the unsigned residue of $24d/e^2$, with counts $k_0,k_3,k_4$. If all four slots vanish modulo 19 then $k_0\ge4$. Otherwise the unique vanishing corner leaves three distinct full slots of the same nonzero unsigned class. This bounds the number at the center by
\[
 {\bf1}_{k_0\ge4}\binom{k_0}{2}+k_0\sum_{j=3,4}{\bf1}_{k_j\ge3}\,k_j .
\]
The three counts can be recovered from the Gaussian factors of $e$ by convolution in a group of order five. The function `unsigned_buckets_19` implements this without constructing boards. The complete center $e=65$ has $(k_0,k_3,k_4)=(0,2,2)$.

## Finite-population model

Both laws permute pairs of square flags attached to $e^2-24d,e^2+24d$ at fixed $e$. Thus they keep the exact numbers of empty, single and double hits. The second law only permutes within $d\bmod19$. The candidate geometries always obey positivity, distinctness and the prime-square gcd restriction. The score counts both cells of each of the four slots and the square center. For any required class containing $n_i$ slots of score $i$, the distribution of $h$ slot draws is the coefficient of $v^h$ in $\prod_{i=0}^2(1+v z^i)^{n_i}$, divided by $\binom{\sum n_i}{h}$. This covers all six-, seven- and eight-square masks in this geometry population.

For one unstratified class the full mean is $H_e(k)_4/(M)_4$ with $(k)_4$ the falling factorial. The number of geometries $H_e$ is the Möbius sum of $H(\lfloor M/d^2\rfloor)$ over squarefree divisors $d\mid e$, with coefficients $\mu(d)$, $H(0)=0$ and $H(m)=\lfloor(m-1)^2/4\rfloor-\lfloor m/3\rfloor$ for $m\ge1$. Given two full corners, the covariance of the two remaining full-slot indicators is $-\pi(1-\pi)/(M-3)$ with $\pi=(k-2)/(M-2)$. This calculation concerns draws without replacement. The 19-adic calculation above gives the covariance for a different specified population.

| Center-root tail | Uniform permutation | Permutation within residues modulo 19 |
| --- | ---: | ---: |
| $e\ge5\cdot10^{12}$ | $\le3.206\cdot10^{-28}$ | $\le1.158\cdot10^{-25}$ |
| $e\ge10^{15}$ | $\le3.532\cdot10^{-34}$ | $\le1.275\cdot10^{-31}$ |

These bound the expected number of full configurations and the probability of at least one under the respective permutation law. The second column of bounds uses a worst-case estimate on the residue populations. The comparison between columns therefore gives no estimate of the ratio of physical success rates. The tail proof sums over all split-prime centers, including centers ruled out by the existing support theorem. It works for any coupling of the center laws. For each fixed modulus it gives $O_{q,\epsilon}(E^{-3+\epsilon})$ without a fitted constant, for $0<\epsilon<3$. The code rounds every bound upwards.

## Comparison with archived boards

| Fixed center | Observed 7, 8, 9 (orbits) | Predicted 7, 8, 9 at $q=1$ | Predicted 7, 8, 9 at $q=19$ |
| --- | --- | --- | --- |
| 65 | 0, 0, 0 | 0.3903, 0.01729, 0.0001965 | 0.2272, 0, 0 |
| 425 | 1, 0, 0 | 0.06538, 0.0006888, 0.000003703 | 0.09222, 0.001502, 0.00001277 |

The full-slot inputs for these examples are complete by the Gaussian representation count. For 425 the code supplies seven inequivalent representations $U^2+V^2=425^2$ and uses $24d=2UV$. The observations come from the archived near-grid run through 20,000. Its seven-square records are common scales of Bremner's board. We include 65 for its checked full offset set and 425 for this positive control. Neither is a random choice. Predictions in the table precede any center-support exclusion. The two-row and circle-graph cohorts have different mechanisms for retaining parameters. Their denominators, single-cell and joint counts, and missing records are documented separately. [Calibration](RarityCalibration.md) · [Counts by stratum](../evidence/RarityCalibration.tsv)

For actual primitive boards the cumulative count satisfies $\sum_{e\le E}X_e\ll E^{3/8}(\log(2E))^{12}$. Pulling an auxiliary form back from a fixed birational projection gives a union of curves of total degree $D\ll E^{3/16}$ containing every rational point of the required height. There are finitely many curves below degree 32, and real rational conics and quartics contribute only collision or singular points. For components of degree $d>\log E$, the quadratic degree factor in the Binyamini–Cluckers–Kato bound sums to at most $D^2$. This proves natural density zero for the possible primitive center roots. An effective bound tending to zero for the actual count in each dyadic interval would give a height cutoff. A comparison of that strength with the permutation tail remains open. The two-axis argument separately bounds primitive corner pairs under squarefree step constraints. [Proof in §8](../paper/Manuscript.pdf) · [Arithmetic bounds](RarityActualBounds.md) · [Axis theorem](CubeTransfer.md)

Run `python3 RarityModel.py` in the workshop. Its only numerical inputs are the two fixed centers and the primes through 42,000 used in the Euler bound. It prints the local count, the fixed-center predictions, and the upward-rounded tail bounds. [Source](../research/RarityModel.py) · [Output](../evidence/logs/RarityModel.log)
