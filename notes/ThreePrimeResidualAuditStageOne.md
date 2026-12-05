# Schwarz audit stage-one physical bounds

The signed catalogue reduction discharges 18 of the 115 outstanding
certificates. These are all four EEE, all seven CCC and all seven ECC rows
from stage one. Both physical orders of each edge pair are admitted.
[Reduced catalogue](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneReduction.lean)
· [EEE keys](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneEEE.lean)
· [CCC keys](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneCCC.lean)
· [ECC keys](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneECC.lean)

## Edge bounds

After independent conjugation and cancellation of a common factor, the
two corner roots are a Gaussian integer and its conjugate. A vanishing
exceptional edge gives the projective comparison of their squares at the
split component. The reduced factor norm is the squared complement divided
by the aligned corner content. The strict inequality follows from the odd
left side and even right side of the integral height bound. The EEE and
ECC proofs instantiate the common argument on the actual named columns.
[Edge bound](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOne.lean)

## Corner bounds

The corner argument takes the half-sum and half-difference of the two
oriented residual edge squares. They satisfy the norm balance and are
orthogonal. The pure Gaussian divisor of the real projected relation
gives the integer quotient. The first projection vanishes modulo the
exceptional prime squared, so orthogonality and the other unit projection
force the half-sum to vanish in both components. The norm expansion then
makes the quotient divisible by the fourth power of the exceptional prime.
The strict height follows from the nonzero exceptional offset and the
parallelogram identity. The named theorem proves the projection identities
from the actual weights and the nonzero-offset lemma uses the first row.
[Quotient and height](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneCorner.lean)
· [Signed-layout projections](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneCornerLayout.lean)
· [Named columns](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneNamedCorner.lean)

## Outstanding premises

The reduced catalogue takes the floor vector and all selected physical
bounds from each of 97 certificates. There are 57 certificates from later
stages and 40 from stage one. The remaining stage-one roles and selected
term labels are as follows. [Original ledger](../evidence/logs/ThreePrimeResidualAudit.log)

| Role | Rows | Selected labels |
| --- | ---: | --- |
| CCE | 9 | C_p, C_q, E_r |
| CCE | 4 | D_p, C_q, E_r |
| CFE | 8 | D_q, C_p, E_r |
| CEE | 4 | C_p, E_q, E_r |
| CEE | 3 | D_p, E_q, E_r |
| ECE | 4 | D_p, C_q, E_r |
| EFC | 8 | D_q, E_p, C_r |

The inequalities are from §3 at Schwarz revision
`d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`.
[Source](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md#3-universal-exceptional-row-inequalities)


## Opposite-block comparisons

The corner height implies the strict comparison with the complement.
For exponent one, the edge comparison follows from the reduced factor
norm being at most the squared complement. At exponent two the same
conclusion follows when the aligned content is at least two. The
all-extreme block comparison is still required for the selected D_q
terms in the CFE and EFC rows. [Block comparison lemmas](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneOpposite.lean)

the verification machine checked the three subfamilies, the new
97-certificate reduction, and the block comparison lemmas. The
reduction's axiom audit lists only `propext`, `Classical.choice` and
`Quot.sound`. [Reduction audit](../evidence/logs/ThreePrimeResidualAuditStageOneReduction.log)
· [Comparison audit](../evidence/logs/ThreePrimeResidualAuditStageOneOpposite.log)
