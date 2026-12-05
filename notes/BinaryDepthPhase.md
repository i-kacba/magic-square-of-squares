# Arbitrary-depth binary phase ranks

For each prime `p` of the primitive center root `e`, let `k = v_p(e)`.
Assume that each of the four supplied Gaussian words uses an index in
`{0,k,2k}` at `p`. The actual normalized row then has entries in
`{-1,0,1}`, with at most one zero by the physical extremality lemma.

The cofactor argument applies to these integral normalized rows with all
row scaling parameters equal to one. Its coefficient bound is four,
independent of the actual depths. The eight-profile certificate only
needs this bound, ternary rows with at most one zero, and active
columns separated up to sign. It therefore applies to the actual
valuation matrix. A column with all its indices balanced would be
fixed by conjugation and have zero offset.

The existing four-projective-type theorem aggregates the original
Gaussian generators raised to their actual depths. The full-support
profiles other than 1122 all allow at most three projective types.
The signed 0111 profile is ruled out by the existing small-exponent
obstruction. The signed 0112 profile is ruled out by the existing
corner-edge or edge-edge progression obstruction, according to which
column has coefficient zero. Both physical obstructions apply at
arbitrary depth.

For 1122, the four allowed projective types must all occur. The
existing balanced-prime lemma consequently supplies an exclusive
odd center prime for each doubled direction. The physical layout
test, its positive-sign sharpening, and the half-angle argument all
use the original four words, center norm, and grid offsets.

## Lean results

- `BinaryDepthPhaseRows.lean` proves
  `MagicSquareCenter.BinaryDepthPhase.physical_binary_profiles`.
- `BinaryDepthPhaseTypes.lean` proves
  `MagicSquareCenter.BinaryDepthPhase.all_double_pair_rows`.
- `BinaryDepthPhaseProfiles.lean` proves
  `MagicSquareCenter.BinaryDepthPhase.physical_double_pair`.
- `BinaryDepthPhase.lean` proves
  `MagicSquareCenter.BinaryDepthPhase.rank_three_implies_mixed_point`
  and `MagicSquareCenter.BinaryDepthPhase.rank_four_of_disk_uniqueness`.
  Disk uniqueness is the only additional arithmetic premise for the
  second statement. The first statement has the physical grid and
  binary-index hypotheses only.

## Falsification attempt

`BinaryDepthPhaseCensus.py` enumerates all rank-three spans of the 24
projective ternary rows with at most one zero. For each normal, it checks
that the full allowed row set has at least four projective types and
has active columns separated up to sign. The only surviving profiles
are 0111, 0112, and 1122, with six, five, and four types respectively.
The log gives concrete counterexamples to excluding 0111 or 0112 by
the four-type count alone. These examples concern exponent matrices.
The physical exclusions use the given distinct positive square grid.

The census is independent of the Lean proof. Lean checks the finite
catalogues with `decide +kernel`.

