# Original center root on the 24/25 edge

`MagicSquareCenter.EdgePole.quartic_six_prime_height_of_board` proves
\(10^{22}\le e\) for the original center entry \(e^2\) of an injective
magic square of positive squares, with either physical edge of absolute
normalized offset \(24/25\).

Normalize the input once to a primitive grid at root \(5g\), where
\(5g\mid e\). The signed upper cover of this primitive grid gives quartic
blocks \(D,A,B_h,C_h\) with \(g=DA B_h C_h\). The local prime bounds and
the quartic height window apply to these four explicitly retained
blocks. If \(e<10^{22}\), they are all prime, so \(5g\) has at most five
distinct prime divisors. The six-split-prime theorem applied directly
to the primitive grid at \(5g\) gives at least six. The argument uses
the exact block product of that primitive grid. A second choice of
quartic coordinates would be irrelevant to the prime count.

- [Board corollary](../lean/MagicSquareResearch/EdgeQuarticSixPrimeHeight.lean)
- [Fixed-block height window](../lean/MagicSquareResearch/EdgeQuarticJointHeight.lean)
- [Six split primes](../lean/MagicSquareResearch/EdgeBinaryQuarticMinimalArithmetic.lean)
- [Kernel audit](../evidence/logs/EdgeQuarticSixPrimeHeight.log)
