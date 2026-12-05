# Saturated A/C certificates for eight first-prime norms

This formalizes the A and C exclusions for the i-kacba contribution to
`MagicSquares.exists_magic_square_squares`. The two top-level results are
`ThreePrimeResidual.EFESaturatedCertificate.frame_nonzero_of_listed_prime`
and `no_layout_for_listed_prime`, with `first = true` for A and
`first = false` for C. The index ranges over 17, 41, 73, 89, 97, 113, 137
and 193 in that order. The determinant result needs a prime norm r distinct
from p. The layout result uses the odd prime norms q and r in the
exact full-prime test. [Lean entry point](../lean/MagicSquareResearch/EFESaturatedCertificate.lean)

For each canonical generator and each of the eight sign triples per matrix,
the table supplies a positive integer content, an optional axial factor,
a primitive homogeneous binary form, and an auxiliary prime. Lean proves
the product identity over the integers for arbitrary x and y, starting with
the actual stripped columns. In a split row, the axial factor is the real or
imaginary coordinate of (ac)² with c = x + iy. The identity and the gcd check
prove exact division by the factor and content. For a prime norm c, its
coordinates reduce to a nonzero pair at the auxiliary prime, even if that
prime equals r. The kernel checks the primitive form at every affine point
and the point at infinity. Homogeneity then applies that check to the reduced
pair, so the form over the integers is nonzero. The axial nonvanishing lemma
and positive content complete the determinant exclusion. [Integer and projective proofs](../lean/MagicSquareResearch/EFESaturatedCertificateCore.lean)

Bounded norm enumeration identifies the possible absolute coordinates of a.
Quarter turns preserve the determinant and simultaneous conjugation of a and
c reverses its sign. These operations cover all signed coordinate pairs.
The exact full-prime frame would require one of the excluded determinants
to vanish. [Orientation and layout proofs](../lean/MagicSquareResearch/EFESaturatedCertificateOrientations.lean)

The Python generator supplies coefficient data. The Lean proof checks the
integer identities, primitivity, and projective exclusions from those data.
Build the core, orientations, data for 17, the 17 corollary, the remaining data,
and the entry point, in that order, on the verification machine.
[Generator](../evidence/EFESaturatedCertificateGenerate.py) · [17 data](../lean/MagicSquareResearch/EFESaturatedCertificateData17.lean) · [Remaining data](../lean/MagicSquareResearch/EFESaturatedCertificateDataOther.lean)

The verification machine check first accepted the complete p = 17 exclusion and then
accepted the remaining seven tables and the combined theorems. All 128 rows
were checked. The axiom report for the combined theorems lists only
`propext`, `Classical.choice` and `Quot.sound`. The data modules report a
tactic-sequencing style warning. [17 axiom audit](../evidence/logs/EFESaturatedCertificate17.log) · [Combined axiom audit](../evidence/logs/EFESaturatedCertificate.log)

## Primitive grid and lifted classes

The joint theorem `primitive_grid_avoids_efe` is about the four original EFE
matrices on a primitive grid of positive squares with center root p²qr.
The two `SamePair` hypotheses include both orders of each physical pair.
The primitive center theorem supplies oddness of the three primes, and
the existing physical-to-signed bridge supplies all signs. The fixed-norm
branch covers every Gaussian orientation. [Grid bridge](../lean/MagicSquareResearch/EFESaturatedCertificateGrid.lean)

The lifted branch applies to the actual coordinates of a in any of the
eight classes `InListedClass`. The residue pairs, in the order of the listed
norms, are (1,4), (5,4), (3,8), (5,8), (9,4), (7,8), (11,4), (7,12).
The common modulus is 832063620694213908. Each class contains an injective
integer progression of Gaussian representatives. The exclusion applies
when the representatives have prime norm. For the classes seeded by norms
17 and 41, that prime norm must equal the seed norm since it divides the
modulus. [Joint theorem and lifted classes](../lean/MagicSquareResearch/EFESaturatedCertificateCongruence.lean)

The A/C lift first removes the axial factor by a universal identity over the
integers. The resulting integer cofactor is congruence-stable, and Lean
checks divisibility of the common modulus by each auxiliary prime times
the corresponding content. If the canonical specialization has a zero
axis for c, the proof chooses a lift among c and the two real shifts by the
modulus. A nonzero quadratic second difference guarantees a lift with
a nonzero axis. This lets the proof use the exact canonical identity,
cancel content over the integers and retain the original projective residue
of c at the auxiliary prime. [Universal axial factorization](../lean/MagicSquareResearch/EFESaturatedCertificateAxial.lean)

The verification machine check built the axial terms, axial factorization, grid bridge
and joint theorem in the shared slot. The joint theorem lists only
`propext`, `Classical.choice` and `Quot.sound`. [Axiom audit](../evidence/logs/EFESaturatedCertificateCongruence.log)
