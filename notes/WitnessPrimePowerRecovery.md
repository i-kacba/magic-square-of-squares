# Prime-power recovery from three unit offsets

Take a primitive nine-distinct-positive-square grid with center
root \(e=mq^k\), where \(q\) is prime, \(q\nmid m\), and \(k\geq1\).
At most one of the opposite-pair offsets \(a,b,a+b,a-b\) is
divisible by \(q\). Divisibility of two would imply divisibility
of both \(a,b\), since the determinant of their linear forms is
\(\pm1\) or \(\pm2\). The prime \(q\) is odd and split by the
primitive-center residue theorem.
[Primitive center](../lean/MagicSquareResearch/Primitive.lean) · [Distinct directions](../lean/MagicSquareResearch/WitnessDescent.lean) · [Split condition](../lean/MagicSquareResearch/ResidueBranches.lean)

## From square pairs to a signed Gaussian error

Start with a supplied split factorization of \(m^2\).
The finite list \(W_m\) consists of the squares of all Gaussian
products of norm \(m^2\), with one representative per Gaussian
unit before squaring. For an opposite pair at \(e^2\pm d\), the
completeness lemma for Gaussian products gives, up to sign,
the offset of a column
\[
\beta^i\bar\beta^{\,2k-i}F,\qquad
0\le i\le 2k,\qquad N(\beta)=q,\qquad F^2\in W_m.
\]
If \(0<i<2k\), the column contains the rational factor \(q\)
and its offset is divisible by \(q^2\). A \(q\)-unit offset
therefore forces \(i=0\) or \(i=2k\). Conjugating the
complementary word when needed gives a single projector
\[
P(Z)=\operatorname{Im}(\overline{\beta^{4k}}Z),\qquad Z\in W_m.
\]
For the fourth column the assignment still allows every interior
exponent \(1,\ldots,2k-1\).
[Completeness of Gaussian products](../lean/MagicSquareResearch/WitnessOffsetEnumeration.lean) · [Block and unit-projection lemmas](../lean/MagicSquareResearch/WitnessPrimePowerGrid.lean)

When both corners are \(q\)-units, choose any unit edge and
eliminate the other edge. This gives a signed \((1,1,1)\)
relation. If one corner is exceptional, the other corner and
both edges are units. Eliminating the exceptional corner gives
the signed \((2,1,1)\) relation. Distinct grid values imply
distinct absolute offsets and therefore distinct stripped words.

The \((1,1,1)\) error is nonzero because it has odd real part.
A vanishing \((2,1,1)\) error would make the doubled vector the
midpoint of two equal-length signed vectors of its own length.
The parallelogram identity forces the other two vectors to
agree, which would repeat an absolute edge offset.

Every \(\beta^j\) is primitive in its two integer coordinates.
A common rational prime would divide its norm and hence equal
\(q\). In the split component modulo \(q^2\) in which
\(\bar\beta\) is a unit, divisibility of both coordinates by
\(q\) would make the square of this unit power zero. For a
nonzero signed error \(S\) with \(P(S)=0\), Bézout's identity
therefore gives an integral scalar multiple of \(\beta^{4k}\).
The norm of the primitive direction is exactly
\[
N\big(S/\gcd(\Re S,\Im S)\big)=(q^k)^4.
\]
The search takes the integer fourth root \(Q=q^k\). It has no
input limit on \(q\) or \(k\). The triangle inequality gives
\(Q\leq 2m\) even in the weighted case.
[Power primitivity and norm recovery](../lean/MagicSquareResearch/WitnessPrimePowerRecovery.lean)

## Completing the missing blocks

The old logs record no fourth root \(Q>1\) coprime to \(m\),
before the trial of a Gaussian generator. This test already
includes all powers \(q^k\), since every such power is also
coprime to \(m\). The replay reads the log records, checks
their block identities and word counts, and checks the signed
sum count for each block. It subtracts the old weighted block
set from the 116-block census and enumerates only the
remaining 60 blocks.

| Relation | Blocks | Signed sums | Primitive fourth powers |
|---|---:|---:|---:|
| Old \((1,1,1)\), reused | 116 | 7,382,348 | 21,422 |
| Old \((2,1,1)\), reused | 56 | 18,418,872 | 13,860 |
| New \((2,1,1)\) | 60 | 3,728,172 | 7,562 |

The 60 new blocks are the other 55 small squarefree blocks and
the five smaller higher-power blocks. Their \(m\) ranges from
1885 to 132553. Their coprime fourth-root set was empty.
Together the two weighted runs cover the same 116 blocks as the
unweighted run, including the 40 with \(m>10^{15}\).
[Old ranges](WitnessExtremePrime.md) · [Old weighted ranges](WitnessExceptionalPrime.md) · [Replay](../evidence/witness/exceptional_prime_power.py) · [New run and log audit](../evidence/witness/exceptional_prime_power.log)

For any retained \(Q\), the replay checks whether it is a
split-prime power, reconstructs the Gaussian fourth-power
direction and derives all four offsets from the two edge
offsets. The exceptional pair is checked directly by the
integer square roots of \(e^2\pm a\). This allows every
internal weight. The nine roots, distinctness and the eight
line sums are checked for each reconstructed board. This
stage received no candidate in the new run.

A separate \(k=2\) control uses \(m=1105\) and \(q=37\).
It recovers a fourth root of norm \(37^2\) from the primitive
direction \(\beta^8\), then checks an extreme pair and an
interior pair with exponents \((3,1)\). The interior offset has
valuation two at 37. [Control](../evidence/witness/exceptional_prime_power_control.log)

## Kernel scope

The theorem primitive_grid_inverse starts with actual
positivity, distinctness and primitivity of the grid and the
complete supplied complementary factorization. It produces
three distinct squared words, the surviving signed relation,
and the primitive norm \((q^k)^4\). It imposes no extremality
at the primes of \(m\) and no upper bound on the exponent.
The finite census across the 116 blocks is computational
evidence. The preceding kernel certificates at \(m=1105\)
cover the original representative cases.
[Grid bridge](../lean/MagicSquareResearch/WitnessPrimePowerGrid.lean) · [Grid audit](../evidence/witness/exceptional_prime_power_grid_lean.log) · [Recovery audit](../evidence/witness/exceptional_prime_power_recovery_lean.log)
