# Row and column signs on physical valuation matrices

`physical_not_coherent` excludes a choice of row and column signs making
all normalized weights nonnegative on a primitive physical board. The
prime exponents and the number of primes are arbitrary.
[Physical exclusion](../lean/MagicSquareResearch/SquareOrthant.lean)

The row signs orient the Gaussian generators. The column signs select
each Gaussian word or its conjugate. For prime `pᵢ`, the chosen side then
has at least `kᵢ` copies in every oriented word. Fixing a row and deleting
its possible exceptional column raises that exponent to `2kᵢ` in all three
retained words. The resulting primitive divisor has norm `e pᵢ^kᵢ ≥ 5e`.
The common-factor lemma bounds the squared norm strictly below `3e²`.
The bound covers both weighted and unweighted layout relations.

For a squarefree center root, each normalized row is ternary and has
at most one zero. For coefficient magnitudes `(1,1,1,2)`, absorb the
coefficient signs into the columns and consider the resulting row.
If the heavy entry vanished, the three light entries would be signs
whose sum is odd. Otherwise the three light entries must sum to the
opposite of twice the heavy sign. Exactly one light entry vanishes
and the other two oppose the heavy entry. Flipping the heavy column
and aligning each row then gives the excluded nonnegative orientation.
The theorem handles every position of the heavy entry and all coefficient
sign choices. [Profile exclusion](../lean/MagicSquareResearch/SquareOrthantProfile.lean)
