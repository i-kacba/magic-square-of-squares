# Prime content of physical offsets

Let the center entry be $e^2$, with $e>0$. Fix a prime $p\mid e$ and put $k=v_p(e)$. In any Gaussian factorization fitting the four physical displacements in absolute value, let $t$ be the index of the chosen Gaussian prime above $p$ in the column for displacement $d$. The reduced offset satisfies

$$
v_p(\operatorname{den}(d/e^2))=2|t-k|.
$$

If $t\ne k$, then $v_p(|d|)=2\min(t,2k-t)$. If $t=k$, then $p^{2k}\mid d$ and the reduced denominator is prime to $p$. This includes $d=0$. The hypotheses are primitivity, positive squares and an absolute fit of the words, as in the physical factorization used for the rank theorem. The proof also applies when some cells coincide. [Physical factorization](../lean/MagicSquareResearch/CenterGaussianWords.lean) · [Rank theorem](../lean/MagicSquareResearch/CenterRankThree.lean)

## Proof

Write $m=\min(t,2k-t)$. The Gaussian multiplicities of the entire column word $w$ are $t$ and $2k-t$. The two Gaussian prime powers are coprime, so their product divides $w$. Removing $p^m$ gives $w=p^m u$. When the exponents differ, the prime with larger exponent still divides $u$. Divisibility by the other prime would raise its multiplicity in $w$ beyond $m$. [Word multiplicities](../lean/MagicSquareResearch/CenterPhaseRelationsValuations.lean) · [Local proof](../lean/MagicSquareResearch/CenterOffsetDenominatorLocal.lean)

Thus $p\mid N(u)$ and $p\nmid u$ in the Gaussian integers. If $p$ divided either coordinate, reduction of $N(u)=\Re(u)^2+\Im(u)^2$ modulo $p$ would force divisibility of both. Since $p$ is odd, $2\Re(u)\Im(u)$ survives reduction. Scaling the word multiplies this offset by $p^{2m}$. In the balanced case this scaling gives all the required divisibility for any remaining coordinates. [Coordinate and content theorems](../lean/MagicSquareResearch/CenterOffsetDenominatorLocal.lean)

The reduced denominator is $e^2/\gcd(e^2,|d|)$. Applying prime factorization and the content result gives the displayed formula in all four columns $a,b,a+b,a-b$. For $q_j=d_j/e^2$, the absolute weight matrix has entries $v_p(\operatorname{den}q_j)/(2k)$. Every choice of Gaussian factors and absolute fit for these rational offsets therefore gives the same absolute matrix. [Denominator identity](../lean/MagicSquareResearch/DenominatorHeight.lean) · [Physical valuations and matrix equality](../lean/MagicSquareResearch/CenterOffsetDenominator.lean)

## Common divisor test

For the reduced denominators $D_0,D_1,D_2,D_3$ in the order $a,b,a+b,a-b$ (each divided by $e^2$), put $G=\gcd(D_0,D_1,D_2,D_3)$, $L=\operatorname{lcm}(D_0,D_1)$ and $C=\gcd(G,L/G)$. The first two denominators already determine the least common denominator of the four, because addition and subtraction introduce no extra denominator. On the primitive board, $L=e^2$. All three numbers can therefore be read from the rational displacements at any scale.

At a prime of depth $k$ on the primitive board, at most one column can use a nonextreme index. Take that column, or any column if all are extreme. For its index $t$ let $v=|t-k|$. The four denominator exponents are $2v,2k,2k,2k$ up to permutation, so $v_p(C)=2\min(v,k-v)$. In particular, if the original center root contains at most three distinct primes congruent to 1 modulo 4, then some split prime square divides $C$. The same implication holds if $L$ has at most three prime factors counted without multiplicity, even if the original scale has additional prime factors. A nonzero phase relation with product in $\mu_4$ also forces this square divisor at any scale. [Theorems](../lean/MagicSquareResearch/MixedPhaseDenominatorGCD.lean) · [Kernel](../evidence/logs/MixedPhaseDenominatorGCD.log)

For every fitted primitive board $C=1$ holds exactly when every local index is an endpoint or a midpoint. If a prime has depth at most three, it has exponent exactly two in $C$ whenever its row contains any other index, and exponent zero otherwise. [Binary row and all-prime criteria](../lean/MagicSquareResearch/MixedPhaseDenominatorBinary.lean) · [Kernel](../evidence/logs/MixedPhaseDenominatorBinary.log)

For distinct primes $p,q,r$, every board with center root $p^3qr$ satisfies $C=p^2$. At $p^2q^2r$ the only possibilities are $p^2,q^2,(pq)^2$. These assertions take the eight original lines and square entries as input. Primitivity follows from the count of five prime factors with multiplicity: removing a common prime would leave a board with at most three distinct split primes but only four factors counted with multiplicity. [Proof for both patterns](../lean/MagicSquareResearch/FiveFactorDenominators.lean) · [Primitivity](../lean/MagicSquareResearch/FiveFactorPrimitivity.lean) · [Kernel](../evidence/logs/FiveFactorDenominators.log)

## Verification

Compile CenterOffsetDenominatorLocal and then CenterOffsetDenominator using the workshop's short Lean slot. [Local axioms](../evidence/logs/CenterOffsetDenominatorLocal.log) · [Physical theorem axioms](../evidence/logs/CenterOffsetDenominator.log) · [SHA-256 manifest](../evidence/logs/CenterOffsetDenominator.sha256)
