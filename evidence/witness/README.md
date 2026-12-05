# Witness search for MagicSquares.exists_magic_square_squares

The center entry is `e^2`. A hit requires `0 < a < b`, `b != 2*a`, and membership of `a`, `b`, `a+b`, and `b-a` in the same set of positive opposite-pair offsets. The scripts use integer arithmetic throughout. For each tested center they check the generated offset count and both integer square roots for every offset. A hit would print all nine roots after checking all eight line sums, positivity, and distinctness.

## Computational runs

| Run | Scope | Result |
| --- | --- | --- |
| [H33 inverse control](H33-inverse.log) | Cofactor `13^3*17^3` | 637,098 signed triples, zero retained prime-power values |
| [H33 direct control](H33-direct-460000-500000.log) | 1,414 centers, `463237 <= p <= 499973`, exponent one | Zero hits |
| [H34 inverse](H34-inverse.log) | `e = 13^3*17^4*p^k > 10^15`, `p > 40000` split prime, `k >= 1` | 1,349,502 signed triples, zero retained prime-power values |
| [H34 direct](H34-direct-5449000-5460000.log) | All 339 eligible centers for `5449000 <= p < 5460000`, exponent one, `e > 10^15` | Zero hits |
| [Explicit center](explicit-0.log) | `e = 1553410648908625`, 4,287 offsets | Zero hits |
| [Explicit center](explicit-1.log) | `e = 1907438495847625`, 4,287 offsets | Zero hits |
| [Explicit center](explicit-2.log) | `e = 2363152308430225`, 7,812 offsets | Zero hits |
| [Four blocks A, part 1](four-A-1040-4000.log) | `e = 1009^2*1013*1021*p`, `1040 <= p < 4000`, 185 centers | Zero quartets and zero hourglass triples |
| [Four blocks A, part 2](four-A-4000-9000.log) | Same family, `4000 <= p < 9000`, 285 centers | Zero quartets and zero hourglass triples |
| [Four blocks B](four-B-12000-16000.log) | `e = 37^3*41^2*1009*p`, `12000 <= p < 16000`, 213 centers | Zero quartets and zero hourglass triples |

The direct runs enumerate D(e) for each center independently of the inverse filter. They skip a pair only after its sum exceeds the largest available offset, fails the noncollision condition, or is absent from D(e). The inverse result depends on the argument below and an unchecked Python enumeration.

The four-block batches require `e > 10^15`, a new split prime `p`, and `P^2 < e` for every block P. They checked 923,289 pairs whose sum fits below the largest offset. Each true sum in D(e) would test the global hourglass hypothesis that no positive, distinct offsets `a < b < a+b` ever belong to one D(e). The scanner prints the six roots and checks for the fourth offset before retaining such a case. The four-prime support differs from Schwarz's restricted `p^2*q*r` search and from the previous witness batches. Its root ranges exceed the published MagicNumbers global campaign and Schwarz's smooth-center campaign. [Source](four_block.py) · [MagicNumbers](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fcompleted-validation-20261004%2FREADME.md) · [Schwarz](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28/research/coupled-p2qr-scan/README.md)

## Lean 4.33.1 results

- `MagicSquares.Witness.offset_gaussian_norm` exhibits a Gaussian integer of norm `e^4` from two opposite square entries. `MagicSquares.Witness.gaussian_prime_block` proves that every Gaussian integer of norm `p^n*q` with `p ∤ q` is accounted for by a split of the `p` block. [Source](../../lean/MagicSquareResearch/WitnessGaussian.lean) · [Axiom audit](../logs/WitnessGaussian.log)
- `MagicSquares.Witness.offset_mem_gaussian_products` proves that every positive offset is present in the finite Gaussian enumeration for any supplied coprime split-prime factorization of `e^2`. [Source](../../lean/MagicSquareResearch/WitnessOffsetEnumeration.lean) · [Axiom audit](../logs/WitnessOffsetEnumeration.log)
- `MagicSquares.Witness.not_admissible_of_no_normalized_quartet` takes the absence of a normalized quartet to the absence of an admissible grid at the same root. The proof covers all corner sign choices and both orders. [Source](../../lean/MagicSquareResearch/WitnessAdmissible.lean) · [Axiom audit](../logs/WitnessAdmissible.log)
- `MagicSquares.Witness.not_admissible_at_1000000026367277` excludes the first H34 center by checking its complete Gaussian enumeration with kernel `decide`. [Source](../../lean/MagicSquareResearch/WitnessH34First.lean) · [Axiom audit](../logs/WitnessH34First.log)
- `MagicSquares.Witness.no_hourglass_at_1104569400928537` and `not_admissible_at_1104569400928537` exclude the hourglass and the full square at exactly `1009^2*1013*1021*1049`, the first center of family A. The other centers in the table have computational results. [Source](../../lean/MagicSquareResearch/WitnessFourBlock.lean) · [Axiom audit](../logs/WitnessFourBlock.log)

## Independent pair reduction

The test at `e = 19897` has two distinct positive opposite offsets below the center, with sum below the center. One pair's root gcd is 101 and the other's is 197. Dividing by either scale destroys the integrality of a root in the other pair. Their independently reduced centers are 197 and 101, with least common multiple 19897. This example tests descent by pairwise scaling.

The global lemma `primitive_reduced_pair_centers_lcm` gives the same least-common-multiple identity for any two distinct opposite pairs of a primitive candidate. If an odd prime dividing e divided both reduction scales, it would divide two different directions among `a, b, a+b, a-b`. The two linear forms have determinant ±1 or ±2, so the prime would divide both corner parameters and all nine entries. A uniform height bound on any two reduced centers would bound e by their product. Separate reductions alone recover the original height when the two pairs are recombined. [Source](../../lean/MagicSquareResearch/WitnessDescent.lean) · [Axiom audit](../logs/WitnessDescent.log)

A quarter-turn sends the corner parameters `(a,b)` to `(b,-a)`, and a left-to-right reflection sends them to `(b,a)`. These operations generate every signed permutation of the corner pair while preserving the center and the corner and edge roles. A prime exceptional at an edge pair cannot be moved to a corner pair by these symmetries. A descent restricted to a selected corner or edge orbit therefore needs a separate argument for the other orbit. [Source](../../lean/MagicSquareResearch/WitnessDescent.lean)

## Relative phases

The fixed `(0,1,3)` relative-phase experiment checked 1,020 signed errors. The exact square-unit reconstruction test and a kernel exclusion for the entire prescribed parameter slice are recorded with the comparison to earlier hourglass work. [Report](../../notes/WitnessRotation.md)

## Elliptic point lift

The actual secant and tangent on `E_210` lift to two boards with seven equal lines. The dynamic horizontal-secant family with the third parent doubled is excluded over all rational parameters by a projective check modulo 7. [Report](../../notes/WitnessElliptic.md)

Doubling the three Johnstone–Spearman sections at `t = 1/2` gives a board with nine distinct positive squares and seven equal lines. The three possible choices of center are ruled out for the eighth line over every rational parameter by projective checks modulo 17, 7, and 7. [Report](../../notes/WitnessRankThree.md)

## Inverse filter for H34

Write `e = h*p^k` with `h = 13^3*17^4`, `p > 40000` prime, and `p = π*conj(π)`. If two offsets of a primitive candidate were divisible by `p`, the defining linear forms would force all four to be divisible by `p` and every entry to be divisible by `p`. The two independent forms have determinant ±1 or ±2, and `p` is odd. The surviving three offsets therefore satisfy a signed relation with weights (1,1,1) or (2,1,1).

For each `p`-unit offset, the Gaussian representation of the norm `e^2` assigns the entire `p` block to one orientation. Otherwise the representation and both coordinates of its square would be divisible by `p`. Conjugation and sign put the signed offset in the form `Im(π^(4*k)*U)`, where `U` ranges over the 126 signed squares of Gaussian integers of norm `h^2`.

The corresponding signed sum T of U-values satisfies `Im(π^(4*k)*T) = 0`. It is nonzero. A vanishing sum of three equal-length Gaussian vectors would form a nonzero equilateral triangle over the rationals. A vanishing sum with weights (2,1,1) forces the two coefficient-one vectors to agree by equality in the triangle inequality, repeating an absolute offset. The primitive direction of T is thus `±conj(π)^(4*k)`. The Gaussian power has coprime coordinates, since a common prime divisor would divide its norm and would have to be `p`, which would force both Gaussian primes over `p) to divide the power. The script takes the fourth root of the squared length of that primitive direction and checks it is `p^k` before constructing D(e).

## Scope relative to reported searches

Boyer's center families use bounded prime factors, up to 40,000; the maximum listed center entry is for an individual family. Buell, as reported by Bremner, and a distinct Morgenstern search reach the hourglass range `e < 5*10^12`. Auel–Singer report the rational problem open and give geometric results, with no newer search bound in that paper. [Boyer](http://www.multimagie.com/Search.pdf) · [Bremner](http://www.multimagie.com/Bremner2.pdf) · [Morgenstern](http://www.multimagie.com/English/Morgenstern25.htm) · [Auel–Singer](https://arxiv.org/html/2609.09351v1)

MagicNumbers reports a validated search through `e = 10^15` subject to its computational and filter assumptions. Schwarz's `p^2*q*r` ranges omit H34's two higher exponents, the companion smooth-center scan stops at `e = 10^11`, and the related inverse identity experiment covers cofactors only up to `10^6` with a dominant block. H33 is retained as a control. [MagicNumbers](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fcompleted-validation-20261004%2FREADME.md) · [Schwarz coupled scan](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28/research/coupled-p2qr-scan/README.md) · [Schwarz dominant scan](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28/research/prime-support/dominant-identity-scan.md)
