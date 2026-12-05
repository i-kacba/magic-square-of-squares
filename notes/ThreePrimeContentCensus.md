# Common Gaussian content of the 134 named three-prime layouts

This census uses the signed words from \(\texttt{namedWord}\) and the
height inequality in [ThreePrimeLayoutContent](../lean/MagicSquareResearch/ThreePrimeLayoutContent.lean).
It treats all four deletions and all eight independent conjugation choices
for each retained triple. The bounds apply directly to the named signed
layout with distinct odd split-prime norms \(p,q,r\).

## Exact exponent calculation

For row \(i\) let its block size be \(b_i\in(2,1,1)\), and let \(w_{ij}\)
denote the signed weight in column \(j\). Conjugating retained column \(j\)
replaces \(w_{ij}\) by \(-w_{ij}\) simultaneously in all three rows.
For the resulting weights \(v_{ij}\), the two common exponents in row \(i\)
are
\[
 m_i^+=\min_{j\text{ retained}}(b_i+v_{ij}),\qquad
 m_i^-=\min_{j\text{ retained}}(b_i-v_{ij}).
\]
Distinct odd Gaussian prime norms give six different prime factors up to
units. A primitive divisor cannot contain both sides of any row, since
their product is the rational prime. Thus choosing a side with the larger
minimum at each row attains the largest possible primitive norm. Either
side is valid in a tie. The orientation mask in the data uses the bits of
the retained columns in ascending order, with bit one for conjugation.

Writing \(m_i=\max(m_i^+,m_i^-)\), the bound in these orientations is
\[
 p^{2m_0-4}q^{2m_1-2}r^{2m_2-2}<c,\qquad
 c=2\ \text{for a deleted corner},\quad c=3\ \text{for a deleted edge}.
\]
The Lean bridge proves the bound for any chosen sides and any exponents up
to their minima. For each row with its unique intermediate index at a
corner, the census also uses \(\texttt{named_corner_height}\).
[Oriented content theorem](../lean/MagicSquareResearch/ThreePrimeContentCensus.lean)
· [Corner theorem](../lean/MagicSquareResearch/ThreePrimeResidualAuditStageOneNamedCorner.lean)

## Exact comparison and scope

Positive integer combinations of bounds and the three floors \(p,q,r\ge5\)
certify contradictions by cancelling all exponents. The replay searches
positive minimal dependences of at most four vectors in the three
exponent coordinates. It checks each constant product over \(\mathbb Q\).
Each row with no contradiction has an explicit exact feasible triple.
The unpruned list of all 32 content inequalities and every applicable
corner inequality is checked against that triple. In eight nonresidual
rows the witness uses rational magnitudes. These are witnesses for the
inequality system with floors and leave the discrete prime constraints
undecided in those rows.

The replay finds contradictions for 52 of 134 rows. Of those, 17 were
among the prescribed baseline of 27 direct layout exclusions, yielding
35 additional keys relative to that baseline. Fourteen of the 35 also
occur in StageTwo. The independently formalized list is the 21 keys
outside both sets. No other StageTwo quotient or divisor hypotheses enter
these certificates.
[Certificate interpretation](../lean/MagicSquareResearch/ThreePrimeContentCensusCertificate.lean)
· [The 21-key theorem](../lean/MagicSquareResearch/ThreePrimeContentCensusRows.lean)

For example, key 61, \(\mathtt{I0:0000/0110/00*0}\), gives
\(q^2<2p^4\) and \(p^2r^2<3q^2\) by two different deletions.
The exceptional first corner gives \(p^{16}<4q^4r^4\).
Substituting the second bound squared and then the first bound to the
fourth power gives \(p^4<576\), contradicting \(p\ge5\).

All 16 residual keys admit exact witnesses with three distinct primes
congruent to \(1\bmod4\). They certify feasibility of the stated
inequalities. The table therefore supplies no residual layout
exclusion through this family of bounds.

- \((5,17,29)\) witnesses keys 348 and 844.
- \((5,13,17)\) witnesses keys 1906, 2028, 2029, 2030, 2485, 2522, 2525 and 2565.
- \((13,17,29)\) witnesses keys 2153, 2157, 2397 and 2399.
- \((13,29,5)\) witnesses keys 2156 and 2402.

[All 4,288 oriented rows and certificates](../evidence/ThreePrimeContentCensus.json)
· [Replay source](../evidence/ThreePrimeContentCensus.py)
· [Exact replay log](../evidence/logs/ThreePrimeContentCensus.py.log)
