# Counting full primitive boards

## Exact count at a fixed center

For center root $e$, put $m=e^2$. The eight equal-sum conditions give the following magic square, up to the choice of orientation:

$$
\begin{pmatrix}
 m+a & m-a-b & m+b\\
 m-a+b & m & m+a-b\\
 m-b & m+a+b & m-a
\end{pmatrix}.
$$

Let $\mathcal D(e)=\{d>0 : e^2-d,\ e^2+d\ \text{are positive integer squares}\}$. In a full board the four absolute values of $a,b,a+b,a-b$ are distinct nonzero members of $\mathcal D(e)$. The converse follows by inserting the offsets into the array.

If a prime divisor of $e$ fails to be $1\bmod4$, the primitive count is zero. At other centers all full offsets are divisible by 24. Put $M=(e^2-1)/24$ and $A=\{d/24 : d\in\mathcal D(e)\}$. Up to the eight symmetries, the two positive corner slot indices can be ordered $x<y$. The four required indices are $x,y,y-x,y+x$. Distinctness excludes $y=2x$. Primitivity excludes a common divisor $p^2$ of $x,y$ for any prime $p\mid e$.

For each $d\in A$, make a graph on $A\setminus\{d\}$ by removing all multiples of $p^2$ for the primes $p\mid e$ with $p^2\mid d$. Join $z$ to $z+d$ whenever both vertices remain. If the graph has $b_d$ edges in $c_d$ nontrivial components, the number $X_e$ of full primitive boards at $e$ is

$$
X_e=\sum_{d\in A}(b_d-c_d).
$$

Each component is a path. Two consecutive edges $z,z+d,z+2d$ give the slots from $(x,y)=(d,z+d)$, and each eligible board gives exactly one such pair of edges. For example, at $e=65$ the complete offset set is $\{2016,3000,3696,4056\}$ and the count is zero. [Exact controls](Experiments.md#exact-controls)

## Height bounds

Let $N(E)=\sum_{e\le E}X_e$. The manuscript proves

$$
N(E)\ll E^{3/8}(\log(2E))^{12}.
$$

In particular the set of possible primitive center roots has natural density zero. The proof uses a global auxiliary form on a birational projection of the degree-64 surface, gonality of a hyperplane section, and the quadratic dependence on degree in a uniform bound for rational points on curves. The phase calculation excludes real genus-zero quartics through a smooth point of the distinct locus. [Manuscript, §8](../paper/Manuscript.tex) · [Sources](Literature.md#counting-by-height)

For $1\le k\le8$, let $N_k(E)$ count primitive boards up to symmetry with $e\le E$ and at least $k$ of the eight arithmetic progressions having root gcd one. For $E\ge2$,

$$
N_k(E)\ll E^{3/\sqrt{64\cdot 2^{k-1}}}(\log(2E))^{12}.
$$

In particular $N_8(E)\ll E^{3/(64\sqrt2)}(\log(2E))^{12}$. For $k$ specified progressions the same bound holds when the square classes of their root contents relative to the first lie in a fixed finite set. The implied constant may depend on that set. There is also a separate proof of $N_2(E)\ll E^{1/3}$ without the finite group calculation or the rational-curve classification.

The stronger estimate uses a cover of degree $2^{k-1}$ of the base surface, with a model of degree $64\cdot 2^{k-1}$. On an eligible board the additional coordinates can be chosen integral with height $O(E)$. The irregularity argument uses a nine-line orbifold group. The presentation and a relation-checked Todd–Coxeter enumeration are given in the manuscript's proof of *Counting by primitive progressions*. The recorded enumeration closed with 32,768 cosets after 200,838 definitions. The proof also uses Carlson's classification of rational curves on the base surface. [Finite group replay](../paper/orbifold/README.md) · [Sources and attribution](Literature.md#counting-by-height)

These estimates bound growth with $E$. A finite cutoff for all primitive solutions remains open.

## Permutation models

At a fixed center attach two squarehood flags to each slot $d\in[1,M]$, for $e^2-24d$ and $e^2+24d$. Keep the primitive candidate geometries fixed and permute the flag pairs. One law permutes uniformly over all slots, and the other permutes separately within each residue class modulo 19. If there are $H_e$ admissible geometries and $\ell=\lvert A\rvert$ full slots, the first law's expected full count is $H_e(\ell)_4/(M)_4$ for $M\ge4$, with $(t)_4=t(t-1)(t-2)(t-3)$.

The exact residue set for normalized full slots at 19 is $T=\{0,\pm3,\pm4\}$. Among 25 ordered pairs of corner residues in $T^2$, 13 pass the sum test, 13 pass the difference test and nine pass both. If both corner residues are nonzero, the counts are four, four and zero out of 16. The calculator also recovers the actual unsigned residue populations from the Gaussian factors in the example $e=65$.

| Tail in center root | Uniform permutation | Permutation within residues modulo 19 |
| --- | ---: | ---: |
| $e\ge5\cdot10^{12}$ | $\le3.206\cdot10^{-28}$ | $\le1.158\cdot10^{-25}$ |
| $e\ge10^{15}$ | $\le3.532\cdot10^{-34}$ | $\le1.275\cdot10^{-31}$ |

Each bound applies to the expected full count, and hence to the probability of at least one full event, under its specified law. A comparison of this strength with $X_e$ for the actual integers remains open.

Run `python3 RarityModel.py` to reproduce the residue counts, fixed-center expectations at $e=65,425$, and the upward-rounded tail bounds. The calculator uses Python's standard library. The fixed-center offset lists and prime cutoff for the Euler-product bound are in the source. [Calculator](RarityModel.py) · [Observed partial-board counts](Experiments.md#partial-boards)

