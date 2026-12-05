# Two coherent aggregate Gaussian directions

Kacper / i-kacba. `TwoDirectionComposite.excluded` excludes a
realization of the four physical magnitudes by two primitive Gaussian
blocks of odd, coprime norms greater than one. The omitted columns
must be different. Each regular word is the square of the block generator or its
conjugate. At the omission the word is
divisible by every rational prime of the corresponding block norm.
All four words in a block have norm equal to the square of that block
norm. The layout has nonzero, pairwise distinct absolute offsets.
[Interface and layout theorem](../lean/MagicSquareResearch/TwoDirectionCompositeExclusion.lean)

`Block.of_rows` builds this arithmetic input directly from a
nonempty group of distinct prime labels and the original column
weights. In a regular column all rows of the group have the same
extreme sign. At the omitted column all these rows are strictly
interior. At any norm prime a corresponding row then contributes
both conjugate factors, so the exceptional product has the rational
prime as a divisor. The word in each column is the product of the
actual row factors. [Row constructor](../lean/MagicSquareResearch/TwoDirectionCompositeRows.lean)

For a corner omission, select a prime \(p\) of the first primitive
block norm. Its split component modulo \(p^2\) kills the extreme
square and makes its conjugate a unit. The exceptional squared word
and its conjugate vanish in that component. Coprimality makes the
other norm a unit. The existing corner quotient argument gives a
nonzero integer quotient divisible by \(p^2\), with absolute value
less than 12. As \(p\ge5\), this excludes the corner. Applying the same
argument to the other block puts both omissions on the edges.
[Composite components](../lean/MagicSquareResearch/TwoDirectionCompositeBlock.lean) · [Corner proof](../lean/MagicSquareResearch/TwoDirectionCompositeCorner.lean)

For two edge omissions, conjugating one common corner reverses its
imaginary projection. This gives the same relative sign in both
integer edge quotient equations. Their magnitude bounds give
\(|\delta\nu|\le9\). The chosen split component in the first block
then gives \(p^2\mid 2\delta\nu-3\) from the norm equation and the
exceptional square vanishing on both conjugate sides.
The integer \(2\delta\nu-3\) is nonzero and its magnitude is at most
21, completing the contradiction. All calculations apply to balanced
and intermediate exceptional words. [Edge equations](../lean/MagicSquareResearch/TwoDirectionCompositeEdges.lean) · [Kernel log](../evidence/logs/TwoDirectionCompositeExclusion.log)
