# Four distinct primes in the center root

For a primitive magic square of nine distinct positive squares, let the center entry be $e^2$ with $e=pqrs$ and pairwise distinct primes. For each of the four primes $p$, Lean proves the following exclusion at unrestricted height.

$$
p\equiv5\pmod8 \quad\Longrightarrow\quad p^2<2(qrs)^2.
$$

At $p=65557$ and $(q,r,s)=(29,37,41)$ the older bound $p^2<3(qrs)^2$ holds, and all four primes admit a simultaneous positive, distinct, primitive local grid with coprime offsets at the center primes and at 2. The new bound excludes every integer square at this center. [Original square theorem](../lean/MagicSquareResearch/FourPrimeSquarefreeSquare.lean) · [Local control and exclusion](../lean/MagicSquareResearch/FourPrimeSquarefreeControl.lean) · [Kernel output](../evidence/logs/FourPrimeSquarefreeControl.log)

## Physical signatures

For $d=(x,y,x+y,x-y)$, the four opposite pairs have Gaussian words $w_j$ such that $N(w_j)=e^2$ and $|\operatorname{Im}(w_j^2)|=|d_j|$. A fixed Gaussian prime $a_i$ of norm $p_i$ gives the three local factors $\bar a_i^2,p_i,a_i^2$, encoded below as $-,*,+$. Primitivity forces each $p_i$ to split. Squarefreeness makes these three choices exhaustive for every pair. The first two columns are corners and the last two are edges. [Factorization](../lean/MagicSquareResearch/FourPrimeSquarefreeWords.lean) · [Physical signature](../lean/MagicSquareResearch/FourPrimeSquarefreeSquare.lean)

A star in row $i$, column $j$ is equivalent to $p_i\mid d_j$. Each row has at most one star. If several rows have stars in the same column, the square of their prime product divides that displacement. A central column or two columns equal up to global reversal would repeat a cell. On the all-unit branch every prime is at least 29, and the actual sign matrix is nonsingular over $\mathbf F_3$. The full four-row bound below also gives $p_i^2<e$ for every all-unit row. The three-prime small-support exception has no direct four-prime consequence. For primes all $1\bmod 4$ and at least 29, the existing local criterion allows four unit displacements at the center primes and at 2. The workshop also has exact integral opposite-pair controls at $e=69745$ for determinants of magnitudes 8 and 16. Both controls fail the additive layout. [Incidence](../lean/MagicSquareResearch/FourPrimeSquarefreeIncidence.lean) · [Rank on the same matrix](../lean/MagicSquareResearch/FourPrimeSquarefreeUnit.lean) · [Local criterion](../lean/MagicSquareResearch/CenterPrimeLocalCriterion.lean) · [Integral pair controls](../lean/MagicSquareResearch/GlobalQuartetExtremal.lean)

## Both edge equations and the dominant prime

Conjugate any four columns independently. A primitive Gaussian $g$ of odd norm dividing all four words satisfies $N(g)<e$. Indeed the signed squares $Z_j$ have common divisor $g^2$, norm $e^4$, odd real coordinates, and imaginary parts $x,y,x+y,x-y$. The two integers $Z_2-Z_0-Z_1$ and $Z_3-Z_0+Z_1$ are divisible by $N(g)^2$. If $N(g)\ge e$, the strict coordinate bounds put both odd quotients in $\{\pm1\}$. Equality up to sign would make a circle point the midpoint of two points on the same circle and force $|d_2|=|d_3|$. [Four-word bound](../lean/MagicSquareResearch/FourPrimeSquarefreeHeight.lean)

For any orientation, the common powers selected from the four rows thus satisfy $\prod_i p_i^{n_i}<e$. For a retained triple the older common-divisor bound gives $(\prod_i p_i^{n_i})^2<K e^2$, with $K=2$ on deleting a corner and $K=3$ on deleting an edge. In particular a compatible orientation of all four columns is impossible. A compatible triple with a full row is also impossible. Two full proportional rows obey $(p_i p_k)^2<e$. If they share a star at $o$, the three other columns instead give $(p_i p_k)^4<K e^2$. Both bounds allow arbitrary directions in the other two rows. [Monomial filters](../lean/MagicSquareResearch/FourPrimeSquarefreeContent.lean) · [Proportional rows](../lean/MagicSquareResearch/FourPrimeSquarefreeParallel.lean)

A single full row can always be oriented consistently. Therefore $p^2\ge e$ forces its unique star. Deleting the starred column yields $p^4<K e^2$, so $p^4\ge 2e^2$ forces that star onto an edge. A center prime dividing an edge displacement is $1\bmod 8$. This proves the exclusion above for $p\equiv5\bmod 8$. For a row at 5 or 13 a corner is exceptional, and for a row at 17 some direction is exceptional. A general proof that a four-prime integer square must have an exceptional displacement is still missing. [Dominant-row proof](../lean/MagicSquareResearch/FourPrimeSquarefreeDominant.lean) · [Edge residue theorem](../lean/MagicSquareResearch/ResidueBranches.lean) · [Small primes](../lean/MagicSquareResearch/SmallCenterDirections.lean)

## Finite census

The census identifies a column with its negative, permutes or conjugates prime rows, and permits swaps within each physical pair. Before filtering, 40 nonzero projective columns give $\binom{40}{2}\binom{38}{2}=548340$ ordered pairs of unordered pairs. The Python census applies row-star incidence, four-column frustration, triple frustration with a full row, and the all-unit rank condition. Its breadth-first traversal checks every member of every surviving orbit. Numeric counts come from the script. Lean establishes the necessity of the filters. [Census source](../evidence/FourPrimeSquarefreeCensus.py) · [Output and all five unit representatives](../evidence/logs/FourPrimeSquarefreeCensus.log) · [Physical filters](../lean/MagicSquareResearch/FourPrimeSquarefreeSquare.lean)

| Signatures passing these filters | Labeled signatures | Switching classes |
| --- | ---: | ---: |
| All-unit, determinant magnitude 16 | 12 | 1 |
| All-unit, determinant magnitude 8 | 336 | 4 |
| At least one star, with at most one star per column | 29,424 | 187 |
| At least two stars in a common column | 29,088 | 228 |
| **Total** | **58,860** | **420** |

These 420 classes survive the stated filters before the prime-size inequalities. Among them, 26 have proportional full rows and 79 have proportional rows containing a star. The two counts may overlap. The bound for proportional rows applies to each such pair. Realization by a primitive integer square requires further arithmetic. Under a row permutation each prime moves with its row.

## Prior work

The local workshop contains four-prime controls, center scans, and a mod-three rank theorem. The reviewed Schwarz tree and MagicNumbers document bundle contain related composite-block and conditional four-prime results. We found no complete four-row switching census in these sources. The all-four content inequality is Schwarz's arbitrary-four-offset corollary; the proof here formalizes its squarefree application and combines it with the corner/edge residue theorem. MagicNumbers' four-pair result uses an exceptional edge and two specifically paired ordinary corner orientations. [Schwarz, composite blocks, d35c18f](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/composite-blocks.md) · [MagicNumbers four-pair audit, bundle 28f3de3](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Ffour-pair-20260910%2FAUDIT.md) · [Workshop four-block check](../lean/MagicSquareResearch/WitnessFourBlock.lean)

The source and log hashes are in the [manifest](../evidence/logs/FourPrimeSquarefree.sha256).
