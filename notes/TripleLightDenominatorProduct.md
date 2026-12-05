# Reduced denominators for a signed 1,1,1,2 phase relation

Let a positive integer square satisfy the eight line equations, with nine distinct positive square entries and center $e^2$. Fix Gaussian representatives of norm $e^2$ for the four offsets in the physical order $a,b,a+b,a-b$. Assume their rational span of torsion relations contains a signed vector of absolute values $1,1,1,2$. Write $h$ for the position of 2. This hypothesis selects a family of candidate boards.

Let $D_j$ be the reduced denominator of the corresponding offset divided by $e^2$. Put $L=\operatorname{lcm}(D_0,D_1)$, $G=\gcd(D_0,D_1,D_2,D_3)$, and $d=\sqrt L$. Here $d$ is the center root after removing the common square scale.

## Every height

For each prime of $d$ with exponent $k$, the four denominator exponents have one of two forms. In a row of half weight, $k$ is even, the exponent at $h$ is $k$, and the other three are $2k$. In a row with a zero weight, one light column has exponent zero and the remaining three have exponent $2k$. At least two different half-weight primes occur, with different minority light columns in the signed rows. A prime outside $d$ has zero exponent throughout. [Valuations](../lean/MagicSquareResearch/TripleLightDenominatorRows.lean)

Summing the exponents and taking their minimum yields
\[
 D_h\prod_{j=0}^3D_j=L^4,\qquad D_hG=L,\qquad G\mid D_h,\qquad \gcd(G,L/G)=G.
\]
There are distinct primes $p,q$ with $p^2q^2\mid G$. For both primes the exponent in each light denominator is twice its exponent in $D_h$. In particular exactly one of the four observed denominators equals $L/G$, so the denominators identify the doubled direction. [Product and uniqueness](../lean/MagicSquareResearch/TripleLightDenominatorProduct.lean)

The doubled denominator is at least $d$. It equals $d$ exactly when all three light denominators equal $L$. In this case every row has half weight in the doubled direction. The [grouped-prime proof](../lean/MagicSquareResearch/TripleLightSixAllHalfBlocks.lean) excludes a doubled corner in this configuration at any height. Thus a doubled corner forces $D_h>d$ and at least one of the other denominators below $L$. A doubled edge is still possible under these tests. [Original-board theorems](../lean/MagicSquareResearch/TripleLightSixHeavyEdge.lean)

## Six prime occurrences

Suppose $d$ has exactly six prime factors counting multiplicity. There exist primes $p,q,r,t$ with $p,q$ distinct from each other and from both $r,t$ such that $d=p^2q^2rt$. The last two primes may coincide. Both $p$ and $q$ have exponent two in the doubled denominator and exponent four in every light denominator. If $r\ne t$, the doubled denominator is $(pqrt)^2$. If $r=t$, it is either $(pqr^2)^2$ or $(pqr)^2$. In the second alternative for $r=t$, the doubled denominator equals $d$, so it must belong to an edge. If the original root $e$ contains only six split-prime occurrences, the primitive root has exactly six occurrences and the removed scale contains no split prime. These alternatives describe necessary conditions. [Classification](../lean/MagicSquareResearch/TripleLightSixFactors.lean)

For the lower bound of six factors and the reduction to the primitive root, see the [five-factor exclusion](DoubleDepthCornerValuations.md).
