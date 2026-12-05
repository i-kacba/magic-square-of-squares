# Shared interior corner at center root `p²q²r`

The common physical corner is impossible when the `r` row is extreme in the three other columns. The `r` index at the common corner may be 0, 1, or 2. This excludes the entire corner part of the fully extreme-`r` family considered in [WitnessSharedInteriorSurface.md](WitnessSharedInteriorSurface.md), without specializing or bounding either depth-two prime. The result uses integer prime-square reductions and the theorem on four squares in arithmetic progression.

## Physical reduction

Write the actual displacements as \((x,y,x+y,x-y)\). Let \(P,Q,R\) be Gaussian generators of distinct prime norms \(p,q,r\). Primitivity permits at most one interior column in each row. An index 1 or 3 in a depth-two row contributes its rational norm to the word. The shared displacement is therefore divisible by \((pq)^2\). Since it is a corner, the two grid equations make all three other displacements agree up to sign modulo \(p^2\) and modulo \(q^2\).

Conjugate each retained word as needed to orient its \(R^2\) factor. Each retained word then has that factor and one of the four pairs of extreme choices at \(P,Q\). The three pairs are distinct because repeated oriented words give repeated absolute displacements. Among three distinct pairs, two have the same \(P\) side and different \(Q\) sides. There is also such a pair with \(P,Q\) interchanged.

At \(p^2\), choose the existing split component that kills the square of the *opposite* \(P\) side. The two retained differences of conjugate squared words reduce to a common unit times \(f(Q^8)\) and \(f(\overline{Q^8})\), respectively. The physical signs give equality up to sign. In the equal branch, factor the difference of the squares of \(f(Q^4)\) and \(f(\overline{Q^4})\). Oddness and the unit norm force one factor to vanish modulo \(p^2\), so \(p^2\) divides one of the coordinates of \(Q^4\). In the opposite branch, \(p^2\) divides \(\Re(Q^8)\), and the ratio of the two conjugate images of \(Q\) has order 16 modulo \(p\). Hence \(p\equiv1\pmod {16}\). The same proof applies with the two primes interchanged.

## Elimination

The equal branch gives \(p^4\le 2q^2\) and the opposite branch gives \(p^4\le 2q^4\), by factoring a coordinate of a Gaussian square and using the coprime rational norms. Together the two directional restrictions yield \(p^4\le 2q^4\) and \(q^4\le 2p^4\). Neither equal branch can occur. For example, \(p^4\le 2q^2\) would imply \(q^4\le4q^2\), contrary to \(q>2\).

Set \(u=\Re(Q^4),v=\Im(Q^4)\). Then \(p^2\) divides \((u-v)(u+v)\), and \(p\) cannot divide both factors since \(u^2+v^2=q^4\) and \(p\) is odd. The divisible factor is nonzero and its absolute value is strictly less than \(2p^2\), since \((u-v)^2+(u+v)^2=2q^4\le4p^4\) and the other factor is nonzero. Its absolute value is thus exactly \(p^2\), and the other factor squares to \(2q^4-p^4\). Applying the same argument at \(q^2\) gives a square equal to \(2p^4-q^4\). If \(p<q\), the four squares
\[
  2p^4-q^4,\quad p^4,\quad q^4,\quad 2q^4-p^4
\]
have common positive difference \(q^4-p^4\). Reverse the order if \(q<p\). This contradicts the four-square progression theorem.

## Formal result and controls

- `grid_excluded` takes the physical Gaussian representation of a primitive centered grid. It derives the endpoint indices at the three retained columns in the two depth-two rows. `square_excluded` transfers this to the original integer array with eight magic lines and obtains primitivity from `FiveFactorPrimitivity`. [Physical theorem](../lean/MagicSquareResearch/ThreePrimeDoubleInterior.lean)
- The exact controls check that the restriction in one direction can hold for norms 5 and 641, and that both crude ratio bounds with both primes congruent to 1 modulo 16 can hold for norms 97 and 113. Reducing at 17 alone also admits the real-branch example \(Q=2+i\), whose eighth real coordinate is divisible by 17 but not by \(17^2\). These are controls on necessary arithmetic conditions. [Lean controls](../lean/MagicSquareResearch/ThreePrimeDoubleInteriorControls.lean)
- The four-square lemma is adapted from Apache-2.0 licensed open-math-agents at commit `75b0b55c0a347e1981bb8252613fa70dd3426df1`. Its source SHA-256 is `e1917660ffbbdd449cad10babafceddf4b76d4754b8a3438952a4f1fa6b6a53e`. The adaptation imports Mathlib, exposes the original arithmetic lemma, and omits the FormalConjectures wrapper. [Pinned source](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/75b0b55c0a347e1981bb8252613fa70dd3426df1/proofs/Erdos782.erdos_782.variants.no_four_term_ap.lean) · [Local proof](../lean/MagicSquareResearch/ThreePrimeDoubleInteriorFourSquares.lean)

A shared edge gives one doubled retained magnitude modulo each prime square, so the common-unit cancellation can yield a coefficient 2. When `r` is balanced at a retained column, the shared \(R^2\) factor can fail. The shared edge, a retained balanced \(r\) index, and exceptions in separate columns are outside this exclusion.

