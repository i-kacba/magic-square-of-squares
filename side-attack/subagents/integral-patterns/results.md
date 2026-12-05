# Integral conditions from partial magic squares

The prime divisors of corner entries give a filter before testing those entries for integer squareness. The filter rejects the previously reported survivor at center root 4,935,457. Six of 516 boards retained by the six line-character tests through center root 30,000,000 pass the prime support and zero-position restrictions below. Every one of the six fails local squareness. This is a bounded result and leaves the general existence question open.

## Notation and catalogue

Label the physical board `ABC/DEF/GHI`. The signed offsets in those positions are

```
    a   -a-b     b
 -a+b      0   a-b
   -b    a+b    -a
```

The central APs are `DEF BEH AEI CEG`. The other APs are `FAH DCH BGF BID`. For an AP write `(x,w,z)` for its positive roots in AP order, `g` for their common divisor, and `d` for the step of its squared entries, with either sign. Primitive boards in the catalogue are reduced under division of their integer parameters by integer squares. The square masks in `grids.tsv` are strings in physical order, minimized over the eight board symmetries. The canonical parameter triple satisfies `a>b>0`, `a≠2b` and `a+b<m`. The numeric mask records the actual locations in that orientation, with bit zero for A.

There are 9,916 distinct primitive boards, with 9,915 exact-six boards covering all 16 possible six-cell masks up to symmetry. The counts range from 7 to 2,412 per mask. Bremner is the only seven-square board recovered. Three finite censuses and one parameter search were combined:

- For square centers with at least two complete opposite pairs, primitive APs from coprime parameters of opposite parity were bucketed by center root, including scales. This covers the section through `e=10,000,000`. A center divisible by 2 or 3 forces every entry to be divisible by 4 or 9 when two opposite pairs are complete. Each AP displacement is `24` times an integer before multiplication by the square of its scale, so the possible division by two when solving for `a,b` preserves the common square divisor.
- For square centers with one complete opposite pair, at least six squares require a singleton in each of the other directions. The one-direction search fixes its AP and loops over an exact root in one other direction through `e=16,000`.
- If a nonsquare center has six square entries, it has at least two full opposite pairs. Grouping pairs of positive roots by their common half-sum of squares and testing both offsets covers all nonsquare-center boards whose square roots are at most 12,000. Integer primitiveness can retain one factor of 2 shared by the known roots if one of `m,a,b` has insufficient divisibility. The gcd of the three-row determinants of `(1,i,j)` on any six cells is 1 or 2, by direct enumeration of the 84 subsets.
- In the additive row chart for semimagic squares, the first diagonal equation sets the two column differences from column zero to `d` and `−d`. For two populated rows their root triples are APs with this same step. Matching their primitive steps up to a square factor fixes their minimal relative scales. The other diagonal fixes the midpoint relation across rows. The search uses both choices of an intact middle row and an intact pair of exterior rows through primitive parameter `p≤700`. All reconstructions are checked in integer coefficients. Two archives add high-height controls. [Additive row chart](../../my-work/semimagic_geometry.md)

## Proved laws

**[proved] Primitive APs.** Divide by `g=gcd(x,z)`, which also divides `w` for integer APs. The half-sum and half-difference of the primitive endpoints are the two legs of a primitive Pythagorean triple, with primitive middle as hypotenuse. The roots are odd and the hypotenuse has all prime factors 1 modulo 4. Every odd prime dividing a primitive endpoint has 2 as a quadratic residue by reducing `x²+z²=2w²` at that prime. This proves equality of valuations `v_p(x)=v_p(g)` for `p≡3,5 mod 8`, and likewise for `z`. For example it proves the screened parity correlation `v_5(C)≡v_5(gcd(CEG)) mod 2` on any board containing this AP.

With primitive parameters `P,Q` the hypotenuse is `P²+Q²`, and the normalized step up to sign is `4PQ(P²−Q²)`. Thus `v₂(d)=3` exactly when `w/g≡5 mod 8`, and otherwise `w/g≡1 mod 8`. Multiplication of `d` by the odd square `g²` has no effect on either branch. Consequently `(w/g)²≡1+d mod 16`. The endpoint product before absolute values is `P⁴−6P²Q²+Q⁴`. Multiplied by `P²+Q²` it is 1 modulo 4 and 1 modulo 3 by coprimality. With absolute values this gives the previously known product law `χ₁₂(xwz)=χ₁₂(g)`.

For an odd prime dividing the primitive middle, the primitive endpoint ratio `rho` in `F_p` satisfies `rho²=−1`. For `k=2,4,8` and `p≡1 mod 2k` this gives `rho^((p−1)/k)=(-1)^((p−1)/(2k))`. This higher-symbol relation is a consequence of the AP equation at a middle prime.

**[proved] Prime support of a full board.** Every prime of `e` is 1 modulo 4. An inert odd prime in `e` would force all opposite pairs to vanish modulo that prime. If e were even, reduction modulo 8 would force the same at 2. Thus e and every other root are odd and prime to 3, and all entries are 1 modulo 24. A prime `p≡3,5 mod 8` dividing an edge root would propagate to its other endpoints on all three APs where it is an endpoint, since `2` is a nonsquare in `F_p`. Those APs reach the other three edges and e. The coefficient identities would then force every root divisible by p, contradicting primitiveness. Hence edge primes are 1 or 7 modulo 8. A corner root away from its central diagonal content likewise has primes only in those classes. This gives a filter on corner entries: an odd prime `p≡3,5 mod 8` in a corner **entry** would have to be accounted for entirely by the square of the relevant central AP content. That content squared is `gcd(m,offset)`. Simultaneously, after dividing a corner entry by the square of the content of its other AP, only primes 1 modulo 4 may remain. The latter is already enforced algebraically by a primitive sum of two squares of known edge roots.

**[proved] Two simultaneous divisible roots.** For `p≥5`, if two known roots vanish modulo `p`, the nonzero projective vector `(m,a,b)` is proportional to the cross product of their two coefficient rows `(1,i,j)`. Every other zero lies on the same line in the additive array. Every nonzero value of the cross product evaluated at a square cell must have the same Legendre symbol as every other such value. Its absolute value is at most four, since it is an area determinant of three lattice points in the `3×3` array divided by a common factor. The calculation uses only the symbols of `−1,2,3` and depends just on `p mod 24`. The algorithm applies to each partial pattern using only the cells asserted square. In a full board the list is:

| Zero positions, up to physical symmetry | Permitted residues of `p mod 24` |
| --- | --- |
| Corner and edge, with no third zero, e.g. AB | 1 |
| Adjacent corners, e.g. AC | 1 |
| Central edge AP, e.g. BEH | 1, 17 |
| Central corner AP, e.g. AEI | 1, 5, 13, 17 |
| Noncentral AP, e.g. AFH | 1, 7, 17, 23 |

For example, adjacent corners A and C vanishing gives `a=b=−m` and nonzero entries with ratios `−1,2,3` to `m`. Combining their Legendre symbols gives `p≡1 mod 24`. This table also proves that a prime `3 mod 8` divides no root of a primitive full board. A corner containing such a prime would have to share it with its central diagonal, hence with the center, where that residue class is impossible. A prime `5 mod 8` dividing any corner must divide the center. [Table generator](zero_patterns.py)

**[proved] All eight APs primitive.** The four central APs have the same dyadic step residue `0` or `8 mod 16`. Since `a+b` is a sum, this residue is `0`, so `e≡1 mod 8` and `16` divides both `a,b`. Multiplying the AP character equations on `DEF BEH AEI FAH BID` gives `χ₁₂(e)=1`, because all other roots occur twice. The four central APs then make opposite characters equal. The noncentral APs make the four corner characters equal to `χ₁₂(B)χ₁₂(D)`. The preceding sphere law on the primitive outer rows and columns forces `χ₁₂(B)=χ₁₂(D)=1`, through `ABC` and `ADG`. Thus `χ₁₂=1` on all nine roots. Corner roots have all primes 1 modulo 8 because they are simultaneously primitive AP endpoints and primitive AP middles. Their residues and the center are `1 mod 24`, while edge roots are `±1 mod 24`. Any common prime divisor of two roots is `1 mod 24` by the zero-position table, as every three-zero profile contains an AP and is forbidden under the hypothesis. For example, this excludes all primitive full grids with eight primitive APs and `e≠1 mod 24` or a shared prime outside `1 mod 24`.

At `7`, `e` is a unit. The normalized displacements to square opposite pairs are `0,±1`. If one normalized step is nonzero and the other is zero, a full noncentral AP vanishes modulo 7. Both steps nonzero are incompatible with their sum and difference in `0,±1`. Hence `7` divides both steps when every AP is primitive. Together with `24|a,b` and the dyadic law this gives `336|a,b`. The all-primitive family as a whole remains open.

## Screen and combined sieve

**[computed-conjecture]** `screen.tsv` labels hypotheses supported by the finite census and surviving the correction. The scan covers 88,334 pattern-specific features of root signs, signed sums and differences, offsets, contents, residues, valuation parities, ordered Kronecker symbols and higher-power symbols at fixed primes 5, 13, 17, 41 and 97 where defined. Signs for differences and sums are normalized by the odd part modulo 4. The smallest cohorts are descriptive. A low-height third selects constancies and binary equivalences/complements. A simple random holdout among the remaining rows tests the finite-population null of at least 5% failures, with an exact hypergeometric probability for zero failures and Bonferroni correction across 31,091 selected hypotheses. Of 10,853 that clear the threshold, 10,847 have zero observed exceptions in the entire census. Most are correlated or degenerate encodings of the same few structural restrictions. The sampling calculation applies to the locked finite population, and its p-values concern that population alone. For example one statistically supported constancy, `K(m,a−2b)=1` on mask `101010111`, fails at `e=5539313`, where 73 divides both `e` and the oriented `a−2b`. Only the proved restrictions, which use the presence of the required square cells, enter the full-board sieve. [Feature table](screen.tsv)

At square centers through 30,000,000 there are 27,011 positive distinct coprime edge-pair choices after the center support and block-balance conditions and corner local squareness at 2, 3 and all primes of `e`. The six previous line-character tests leave 516 pairs. The dyadic AP test and root prime restrictions on known edges leave all 516. Testing the prime support of unknown corner entries, and all zero profiles forced by their prime factors leaves six. Local corner square checks at all primes of the four known edges leave one of the 516, independently of the corner-factor filter. Local checks at the fixed small primes through 131 leave zero. In the 27,011 there are 13 pairs whose projected eight contents are all 1. Only one, at `e=27,040,441`, passes the six character tests. It fails, among other primes, at 13.

For the previously reported survivor, the corner entry `34291763910889=53²·313²·353²` is divisible by 53, and `53` does not divide `e=4935457`. The opposite corner would be `2e² mod 53`, a nonsquare. The same candidate also fails at 7 and 23. The independent re-run through 1,000,000 reproduces the previous count of 89 locally eligible pairs and zero after the six characters. [Prior six-character derivation](../definite-constraints/results.md) · [30-million sieve log](sieve.log) · [Factor audit](verify.log)

## Field control and reproduction

The field board over `Q(sqrt(17),sqrt(321))` satisfies all twelve line identities with sum 1275 on the eight magic lines. At a prime over 5, `sqrt(17)` reduces to a square root of 2 in `F_25` and `sqrt(321)` can reduce to 1. The zero pattern is `DEF`, permitted in that residue field despite 5 being in the forbidden rational prime class. The zero-position geometry and the endpoint-ratio identity work over fields. Their splitting, higher-character and integer-content consequences use actual rational residue fields and normalized integer Pythagorean triples. The earlier uniform line-character law additionally uses rational integral Hurwitz lifts. Those hypotheses are specific to the rational setting. [Field derivation from prior work](../definite-constraints/results.md#L23)

Run from this directory. The checks verified 21,714 AP instances and 17,268 prime-profile instances in the catalogue, including the seven-square control. The shape-seven cohort has one point, and the bounded searches do not establish which other seven-square masks could occur at unbounded height.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -o census census.cpp
./census center 10000000 > center.tsv 2> center.log
./census nocenter 12000 > nocenter.tsv 2> nocenter.log
./census one 16000 > one.tsv 2> one.log
./census sieve 30000000 > sieve.tsv 2> sieve.log
python3 -B catalogue.py 700 > catalogue.log
python3 -B zero_patterns.py > zero_patterns.log
OPENBLAS_NUM_THREADS=1 python3 -B mine.py > mine.log
python3 -B verify.py sieve.log > verify.log
```
