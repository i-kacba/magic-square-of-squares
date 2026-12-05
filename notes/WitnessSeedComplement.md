# Complementary prime blocks from partial square grids

The source is Bremner's seven-square grid and the 98 catalogued
six-square grids, in distinct dihedral orbits. For normalized
center 1, take the least common multiple \(E\) of the denominators
of the roots of the known square cells. Keep the seed only if
multiplication of all nine cells by \(E^2\) gives integers. This
recovers the least possible integer center root for that normalized
board. Each known square remains an integer square. Every
integer realization with square center and the same normalized
board must clear the same root denominators.

The census factors \(E\) when its bit length is at most 144,
using PARI with a two-second factorization allowance per seed
and exact primality checks. It retains roots with only split
prime factors. Of the 99 seeds, 34 exceed the bit bound and
five have a nonsplit factor. The retained set consists of
Bremner, 48 tangent-conic seeds and eleven pencil seeds.
[Source catalogues](WitnessDoubleSeed.md) · [Exact census](../evidence/witness/seed_complement_census.log)

## Complementary blocks and known words

For each retained \(E\) remove one whole prime block \(p^j\).
A single complement then has root \(E/p^j\). The other
option joins two single complements from different seed
orbits by their least common multiple, with both complements
proper divisors of the join. Require five distinct prime
factors or an exponent at least four, and omit each of the
116 previously tested blocks. The least-cost order is the
number of Gaussian words followed by the value of \(m\).
Take up to eight singles, four joins with Bremner and four
other joins. The replay lists the precise source indices,
removed primes, exponents and word counts.

For a complete square pair at offsets \(\pm d\) in a seed,
with positive roots \(r_+,r_-\), take the Gaussian half-sum
and half-difference. Exact Gaussian division finds its prime
weights. Removing the designated weight block leaves a
word on the complement. In a join, keep the same weight
at each retained prime, and fill the other weights with
zero. This is equivalent to multiplying the squared word
by the real square of the ratio of the two roots, so it
preserves the normalized phase.

Where the full word count is at most 81 the replay uses the
whole set. Otherwise it starts with the balanced word, the
seed words and their conjugates. It also retains their
individual nonzero prime components. For the controlled
products, add the weight vectors of two distinct words from
that base set, retaining sums in the allowed exponent box.
Keep at most 31 conjugate pairs, preferring intact seed
words, followed by fewer nonzero weights, lower sum of
absolute weights and lexicographic order. The balanced
word is retained in addition. This gives at most 63 words
for each restricted block.
[Selection](../evidence/witness/seed_complement_plan.log)

## Inverse search and board check

For each unordered triple of distinct retained words test
all four relative signs for \((1,1,1)\). For \((2,1,1)\)
also try each of the three positions for the doubled word.
The norm of the primitive error direction must be \(Q^4\)
for \(Q=q^k>1\) coprime to \(m\). Check the prime power and
its Gaussian direction. The surviving projections must be
nonzero, distinct in absolute value and members of the
complete \(D(e)\) at \(e=mQ\).

For every recovered prime power the replay builds the full
set \(D(e)\), checks both squares for each of its offsets,
and tries every possible sum of two distinct positive
offsets from that set. It also tests the board obtained from
the selected signed projections. For the doubled relation,
recover the other corner as half the sum of the signed
edges. Every board check evaluates all nine square roots
and all eight line sums. Positivity and distinctness are
required, and repeated normalized boards are discarded by
signed swaps of the corner offsets.
[Prime-power recovery](WitnessPrimePowerRecovery.md) · [Replay](../evidence/witness/seed_complement.py)

## Exact range

The selection has eight single complements, four Bremner joins
and four joins between six-square seeds. All 16 blocks have five
distinct primes and 243 words in their full Gaussian set. The
seed-restricted pools have 39 to 63 words and give 6,555,056
signed trials. In eight pools, every factor has a nonzero weight
in at least one word. In the other eight, one prime stays
balanced in every retained word. A layout obtained from three
such words would have all its offsets divisible by that prime.
[Batch 0–4](../evidence/witness/seed_complement_scan_0.log) ·
[Batch 4–8](../evidence/witness/seed_complement_scan_4.log) ·
[Batch 8–12](../evidence/witness/seed_complement_scan_8.log) ·
[Batch 12–16](../evidence/witness/seed_complement_scan_12.log) ·
[Support audit](../evidence/witness/seed_complement_control.log)

The smallest join comes from removing the indicated entire
prime block from each of source indices 41 and 46. It has
\(m=48423565=5\cdot17\cdot37\cdot89\cdot173\).
Its 63-word trial is supplemented with all missing triples
from the 243-word set. The first index in the sorted full
list ranges over \([0,30),[30,70),[70,243)\). Triples with
all three words in the old pool are skipped.

The completion adds 37,157,280 signed trials for a total of
37,792,656 on this block. In the complete block and each of the
other 15 sampled blocks, every primitive fourth root was 1 or
shared a prime with \(m\). No recovered prime power reached
the \(D(e)\) check, so the run produced no new partial or full
grid.
[Completion 0–30](../evidence/witness/seed_complement_full_0.log) ·
[Completion 30–70](../evidence/witness/seed_complement_full_30.log) ·
[Completion 70–243](../evidence/witness/seed_complement_full_70.log)

## Kernel control

The representative Bremner join uses \(E_1=425\) with the
block \(5^2\) removed and the tangent-conic seed with
\(E_2=6458261970458505061265\) with the block \(17\) removed.
The least common multiple of the remaining roots is
\(m=6458261970458505061265=5\cdot17\cdot113\cdot1175297
\cdot572098304669\).

Lean verifies the two positive distinct source boards,
their seven and six square cells, all eight line sums, and
the least common multiple. It checks that nine explicit
words from the selected pool occur as squares of the
complementary Gaussian products. For these words it
certifies nonzero signed errors for both relations and
excludes every primitive norm \(Q^4\) with \(Q>1\) and
\(\gcd(Q,m)=1\). This kernel statement covers the nine
listed words on this join.
[Lean certificate](../lean/MagicSquareResearch/WitnessSeedComplement.lean) · [Axiom audit](../evidence/witness/seed_complement_lean.log)
