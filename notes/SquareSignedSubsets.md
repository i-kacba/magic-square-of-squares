# Signed subsets of the four physical phases

On any integer magic board with nine distinct positive squares, each
nonzero exponent vector in `{-1, 0, 1}⁴` gives a product different from
both `1` and `-1`. The phases may be any four units satisfying `Projects`
for the normalized opposite-pair directions. The theorem uses the
board hypotheses alone and permits all choices of Gaussian words with
the correct norms and absolute offsets. [Lean proof](../lean/MagicSquareResearch/SquareSignedSubsets.lean)

The 80 characters have 15 possible nonempty supports. A single phase
has nonzero imaginary part. For two phases, a product of `±1` would make
their absolute imaginary parts equal. Three phases use the corner-edge
or edge-edge-corner theorem according to their support. The four-phase
case uses `GlobalQuartet.signed_character_excluded`.
[Support cases](../lean/MagicSquareResearch/SquareSignedSubsetsCore.lean)

The quotient of two subset products has exponent vector `1_S − 1_T`.
Distinct subsets give a nonzero vector, and every signed vector arises
by taking its positive and negative supports. Thus the sixteen subset
products are pairwise distinct modulo phase signs. For the valuation
matrix, an integer kernel vector gives canonical phase product `1`,
which excludes every nonzero vector whose coefficients have magnitude
at most one. [Kernel theorem](../lean/MagicSquareResearch/SquareSignedSubsets.lean)

## Squarefree rank-three census

The exact replay applies the kernel theorem's coefficient test to the
536 projective candidates from the squarefree row census after column
separation and nonvanishing. It removes 16 vectors with support three
and 8 with support four. The remaining 512 vectors are candidates for
further tests. The universal phase and kernel exclusions follow from Lean.
The replay gives the finite counts and the list of removed vectors.
[Replay](../evidence/SquareSignedSubsetsCensus.py) · [Results](../evidence/logs/SquareSignedSubsetsCensus.log)
