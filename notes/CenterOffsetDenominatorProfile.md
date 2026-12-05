# Squarefree rank-three denominator test

For a primitive magic square of distinct positive squares, let the center be $e^2$ with $e$ squarefree. In physical order the displacements are $a,b,a+b,a-b$. For each displacement $d_j$ compute $G_j=\gcd(e,|d_j|)$ and the reduced denominator $D_j=\operatorname{den}(d_j/e^2)$. In every column $D_j=(e/G_j)^2$. Equivalently, $G_j=e/\sqrt{D_j}$. [Squarefree column](../lean/MagicSquareResearch/CenterOffsetDenominatorProfileArithmetic.lean)

If the physical valuation matrix has rank three, its primitive integer relation has absolute coefficients $1,1,2,2$ in some order. Sort the *same physical columns* by those coefficients. Either order within an equal pair works. Then the following table is necessary. [Residual classification](../lean/MagicSquareResearch/SquarefreeResidualProfiles.lean) · [Arithmetic test](../lean/MagicSquareResearch/CenterOffsetDenominatorProfile.lean)

| Absolute coefficient | 1 | 1 | 2 | 2 |
|---|---:|---:|---:|---:|
| $G_j$ | $1$ | $1$ | $g$ | $h$ |
| $D_j$ | $e^2$ | $e^2$ | $(e/g)^2$ | $(e/h)^2$ |

Both $g,h$ exceed 1, $\gcd(g,h)=1$, and $gh\mid e$. At least two distinct primes divide $e/(gh)$. Each divides none of the four displacements. Thus the two full denominators locate the coefficients of magnitude 1, and the two smaller denominators locate the coefficients of magnitude 2. More generally, every nonzero rational kernel relation has absolute coefficient $m$ at each full denominator and $2m$ at each smaller denominator for a common $m>0$. A failed test forces rank four for every absolutely fitted physical factorization. Passing the test is a necessary condition for rank three. [Denominator-only rank implication](../lean/MagicSquareResearch/CenterOffsetDenominatorProfile.lean) · [Positions for arbitrary rational normals](../lean/MagicSquareResearch/CenterOffsetDenominatorProfilePositions.lean)

## Why both unused primes are necessary

With the signed normal fixed, each center prime has one of four projective row types. A row reversal preserves this type. In sorted order, type 0 has its only zero in the fourth column and type 1 in the third. Types 2 and 3 have no zeros and are distinct up to row reversal. The Gaussian word theorem identifies a zero row entry with divisibility of the physical displacement. All four row types occur. Write $B_t$ for the product of the primes of type $t$. These four products are pairwise coprime and each exceeds 1. Then $g=B_1$, $h=B_0$, and $e/(gh)=B_2B_3$. A prime from each of $B_2,B_3$ gives the required witnesses. With additional prime factors, the theorem permits grouping several primes of one type. [Type assignment](../lean/MagicSquareResearch/CenterOffsetDenominatorProfileRows.lean) · [Required types](../lean/MagicSquareResearch/SquarefreeDoublePairRows.lean) · [Group and support identities](../lean/MagicSquareResearch/CenterOffsetDenominatorProfile.lean)

For $e=pqrs$ with distinct primes, all four groups are singletons. The two exceptional gcds are distinct primes. The other two primes have product $e/(gh)$ and neither divides any displacement. If an exceptional column is a physical edge, every prime in that column's gcd is $1\bmod 8$. [Four-prime and edge corollaries](../lean/MagicSquareResearch/CenterOffsetDenominatorProfileFour.lean)

The SHA-256 manifest covers the Lean sources, checked modules, axiom logs, and this note. [Manifest](../evidence/logs/CenterOffsetDenominatorProfile.sha256)
