# Recovering a prime balanced in exactly one column

The center root is \(e=mq\), where \(q\nmid m\) is a new split
prime of exponent one. The \(q\) weight is zero in one column and
extreme in the other three. All weights at prime factors of \(m\)
are allowed. Use the same complete stripped word set \(W_m\) of
squared Gaussian factors of norm \(m^4\) as in the all-extreme
experiment. For roots \(r_+,r_-\) of an opposite square pair,
\(r_+^2+r_-^2=2e^2\). Both roots are odd, so
\((r_++r_-)/2+i(r_+-r_-)/2\) is Gaussian integral with norm
\(e^2\). The imaginary part of its square is the offset.
Conjugation is available independently per column
because \(W_m\) is closed under conjugation. Thus each extreme
offset, up to sign, is the projection
\[
P(Z)=\operatorname{Im}(\overline{\beta^4}Z),\qquad N(\beta)=q,\quad Z\in W_m.
\]
The balanced offset is \(q^2\operatorname{Im} Z\), since the
Gaussian factor in its unsquared column is \(\beta\bar\beta=q\).
[Word enumeration and completeness](WitnessExtremePrime.md) · [Prime recovery](../lean/MagicSquareResearch/ExtremePrimeRecovery.lean)

## Exceptional edge

Write the oriented corner offsets as \(a,b\) and the edge offsets
as \(c=a+b,\ d=a-b\). If either edge is balanced, the other edge
and the two corners satisfy one signed relation with coefficients
\((1,1,1)\). A noncolliding grid requires three distinct words up
to the allowed signs. The previous scan used every unordered triple
of distinct words and all signs up to a global flip. It excluded
every coprime primitive fourth-root candidate independently of
the fourth word and its weight. Those results therefore exclude
the exceptional-edge case on all 116 previously scanned blocks.
[Previous exact ranges and logs](WitnessExtremePrime.md)

## Exceptional corner

Swap corners if needed to denote the exceptional corner by \(a\).
Eliminate \(a\) to obtain \(2b=c-d\). The three extreme words
must give a nonzero signed Gaussian error
\[
S=2Z_b+\epsilon Z_c+\delta Z_d.
\]
If \(S=0\), the two signed edge words have equal norms and sum
to minus twice \(Z_b\). The parallelogram identity gives zero norm
for their difference. Thus they coincide and their projected
offsets agree up to sign, causing a collision.

Choose the doubled word in all possible ways, then choose an
unordered pair of the remaining words and all four relative sign
choices. The sign of the doubled word can be made positive by an
overall flip. Edge order can be swapped with a reversal of the
sign of \(b\), exchanging \(a+b\) and \(a-b\). Consequently this
range covers all noncolliding layouts. For \(n=|W_m|\) it has
\(4n\binom{n-1}{2}\) trials. Recover \(q\) from
\[
q^4=N\bigl(S/\gcd(\Re S,\Im S)\bigr).
\]
The recovery uses a necessary condition for prime \(q\). Testing all
coprime integer fourth roots also examines any composite possibilities
before the exact generator test. The loop has no input bound on \(q\).

For \(m=1105\), fixing the weight at 5 and varying the weight at 13
gives the exact weighted error
\[
17^2(1+2i)^4\big(2\cdot13^2+(3+2i)^4+(3-2i)^4\big)
=28900(-7-24i).
\]
Its primitive norm is \(625=5^4\), so the coprimality test discards
the recovered value 5.

For each retained direction \(D\), extract the Gaussian generators
of norm \(q\) with \(\beta^4=\pm D\) as in the previous scan. Set
\(B=\operatorname{Im}(\overline{D}Z_b)\),
\(C=-\epsilon\operatorname{Im}(\overline{D}Z_c)\) and
\(E=\delta\operatorname{Im}(\overline{D}Z_d)\), so \(C-E=2B\).
The exceptional offset is \(A=(C+E)/2\). The replay tests
\(A\equiv0\bmod q^2\) and checks that \(A/q^2\) is an imaginary
coordinate in \(W_m\). It also checks the three extreme pairs,
their unit offsets and all collisions. For a surviving layout it
checks the exact nine positive squares and all eight line sums.

The exact control uses \(m=1105,\ q=37,\ b=1+6i\).
At center entry \(1671583225\), the balanced offset \(142069344\)
yields roots \(39109,42587\). A zero balanced corner with extreme
offset \(1025661000\) repeats that offset in both edge positions,
so the layout is rejected. [Control](../evidence/witness/exceptional_prime_recovery_control.log)

## Selected complementary blocks

The corner search uses all 40 blocks above \(10^{15}\) from the
all-extreme experiment. This is the 35 large squarefree blocks and
the five large blocks with higher exponents. It also checks all
15 four-prime complementary blocks and the representative \(1105\).
The H33/H34 and three-prime EFE complements each have only two
prime factors. The two fixed complements in the prior direct
four-block batches use different supports.

| Batch | Blocks | Weighted signed sums | Primitive fourth powers |
|---|---:|---:|---:|
| Representative | 1 | 35,100 | 98 |
| Large squarefree | 35 | 1,228,500 | 3,430 |
| Large with higher exponents | 5 | 1,797,672 | 2,172 |
| Four split factors in the complement | 15 | 15,357,600 | 8,160 |

Across the 56 blocks, 18,418,872 trials gave 13,860 primitive
fourth powers. Every fourth root was 1 or shared a prime with
the complementary block. No coprime candidate reached the
exceptional-column lift. The largest complementary block was
\(1000221018682765657337101758121\).

[Replay](../evidence/witness/exceptional_prime_recovery.py) ·
[Representative](../evidence/witness/exceptional_prime_recovery_representative.log) ·
[Large squarefree](../evidence/witness/exceptional_prime_recovery_large.log) ·
[Higher exponents](../evidence/witness/exceptional_prime_recovery_powers.log) ·
[Four-prime complements](../evidence/witness/exceptional_prime_recovery_four.log)

## Kernel certificate

Lean derives both surviving signed relations from \(\mathrm{Layout}\)
and proves the equal-norm midpoint identity. For
\(m=1105=5\cdot13\cdot17\) it checks all distinct triples of the
27 words. For the weighted relation no signed error vanishes or
has primitive norm \(q^4\) with \(q>1\) coprime to \(1105\).
Combining this with \(\mathrm{recover\_prime}\) excludes an
exceptional corner for every eligible prime \(q\) even if the
exceptional offset is left unconstrained.
[Lean source](../lean/MagicSquareResearch/WitnessExceptionalPrime.lean) · [Axiom audit](../evidence/witness/exceptional_prime_recovery_lean.log)
