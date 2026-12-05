# Research supplement

The problem asks for a $3\times3$ magic square of nine distinct positive integer squares. The three rows, three columns and two diagonals must have equal sums. A board is primitive when its nine positive roots have gcd one. Write $e$ for the center root, $m=e^2$ for the center entry and $u$ for the smallest root. The existence question remains open.

[Manuscript source](../paper/Manuscript.tex) · [Lean sources](../lean/MagicSquareResearch/)

| Result | Where to read it |
| --- | --- |
| Four opposite square pairs characterize a full board. Counting consecutive pairs of edges in an offset graph gives its exact count at a fixed center. | [Counting](Counting.md#exact-count-at-a-fixed-center) |
| A primitive board satisfies $4e^3<3u^{12}$, hence $e<u^4$. At least six distinct primes divide the product of the nine roots. At least seven are needed if all of those primes divide $e$. | [Prime support and proof scope](#prime-support-and-proof-scope) |
| The count through center root $E$ is $O(E^{3/8}(\log(2E))^{12})$, with a stronger bound $N_k(E)$ for at least $k$ primitive progressions. | [Height bounds](Counting.md#height-bounds) |
| The congruent-number points on either axis are independent throughout the sixteenth-power height range when all eight progressions are primitive. | [Axis rank](#axis-rank) |
| The quadratic-mean graph through edge root five million contains no four-clique. Other finite calculations include two-row reconstructions and partial boards with six or seven squares. | [Computational results](Experiments.md) |
| Two randomizations of actual offset populations give small expected tail counts under their specified probability laws. | [Permutation models](Counting.md#permutation-models) |
| Earlier searches use different bounds on roots, entries and parameters. | [Literature](Literature.md) |

## Prime support and proof scope

In the centered parametrization the four opposite pairs have displacements of magnitudes $\lvert a\rvert,\lvert b\rvert,\lvert a+b\rvert,\lvert a-b\rvert$. At least three distinct split primes divide $e$, where a split prime is $1\bmod4$; [Brown's MathPages note](https://www.mathpages.com/home/kmath417/kmath417.htm) had stated this earlier, with an argument covering central entries that are sums of two squares in at most four ways. The six-prime condition concerns all nine roots together. Both the six-prime condition and the smallest-root inequality persist under integral common-root scaling.

The manuscript gives a written proof of the six-prime condition. It uses the intermediate Gaussian index at a center prime when exactly three primes divide $e$. In the last five-prime case an outside prime divides three roots on an outer arithmetic progression. The bound on its repeated power contradicts the required size of the midpoint. [Manuscript, §2](../paper/Manuscript.tex)

Lean covers the smallest-root bound `grid_smallest_root_bound`, the five-prime lower bound `official_iff_primitive_five_root_primes`, and the intermediate-index theorem `physical_intermediate`. The three-block analysis also gives `no_primitive_center_root_pqr`, excluding squarefree three-prime centers on primitive boards. It follows Schwarz's work and the ordering correction documented by MagicNumbers. [Smallest-root bound](../lean/MagicSquareResearch/SmallestRootNorm.lean) · [Five-prime theorem](../lean/MagicSquareResearch/SmallestRootSupport.lean) · [Intermediate index and squarefree exclusion](../lean/MagicSquareResearch/ThreeBlockBinarySquare.lean) · [Three-block argument and correction](Literature.md#four-gaussian-phases)

## Axis rank

Place the nine entries in the additive array $H_{ij}=m+ia+jb$ with $i,j\in\{-1,0,1\}$. Its eight arithmetic progressions are its rows, columns and diagonals. A progression is primitive when the gcd of its three roots is one.

Choose a parallel step $D$ and a transverse step $S$ from $a,b$, and write $\lvert D\rvert=nk^2$ with $n$ squarefree. The three points on $y^2=x(x-n)(x+n)$ have abscissae $(e^2+iS)/k^2$ for $i=-1,0,1$. Set

$$
b_n=4n(6/\gcd(6,n))^2,\qquad K_n=\sqrt{(b_n+1)^2+b_n^2},\qquad
\rho=\frac{\log(2e^2)}{\log K_n}.
$$

The general threshold is $\rho\le7$, with a stronger bound from the first doubles. If all eight progressions are primitive, put $q=2^{v_2(S)-2}3^{v_3(S)}$. The manuscript's axis compatibility corollary gives independence when $\rho\le\max(16,2q/3)$ on either axis. In particular, $2e^2\le K_n^{16}$ suffices. The power 16 strengthens the earlier power 8 in this height test. The separate counting exponent for the same eight-progression stratum is $3/(64\sqrt2)$. [Manuscript, §3](../paper/Manuscript.tex) · [Counting theorem](Counting.md#height-bounds)

Among full primitive boards over all heights, $o(Y)$ have at least one squarefree step class at most $Y$. Through center root $E$, there are $o(E^{2/7})$ boards with a rank-two triple on either axis and $O(E^{1/14}/\log(2E))$ boards with at least one step class of the form $p$ or $2p$ for an odd prime $p$. Here the rank of an axis is the rank of the subgroup generated by its three points. [Rank conditions and sources](Literature.md#height-and-rank)
