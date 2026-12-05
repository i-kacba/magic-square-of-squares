# Primitive Gaussian pairs with square hypotenuse product

The search uses `H=s m²`, `K=s n²`, and `e=s m n`. The first
primitive triangle has positive legs `(a,b)` in odd-even order,
and the second has positive legs `(c,d)` in even-odd order.
The integer corner offsets are `A=ac`, `B=bd` with center `e²`.
The hypotenuse-product and common-prime criteria come from
the primitive circle representation. [Circle-height reduction](../lean/MagicSquareResearch/CircleHeight.lean)

## Gaussian generation and the five automatic squares

Every prime dividing a primitive hypotenuse is `1 mod 4`.
For each `p^k` in the factorization of `H`, choose a split prime
`π` or `conj(π)` with exponent `k` to form a Gaussian root
`G=r+is` of norm `H`. If both split primes divided a primitive
Gaussian leg, then `p` would divide both integer legs. Gaussian
unique factorization therefore accounts for all primitive triples
by these choices and units. Simultaneous conjugation changes
the sign of the even leg, so the script fixes the first split
orientation, normalizes the square to positive odd-even legs,
and verifies the expected count `2^(ω(H)-1)` for every `H`.

Write the second Gaussian root as `J=t+iw`, with `J²=d+ic`.
Then `(a+ib)(c-id)=-i(GJ)²`, and
`(a+ib)(c+id)=i(G conj(J))²`. The Gaussian products have norm
`HK=e²`. With real and imaginary parts `M,N` of a product,
`HK±2MN=(M±N)²`. This yields square roots for all four edges
and leaves the center square `e²`. Lean proves these four identities
directly in the integer grid. [Edge roots](../lean/MagicSquareResearch/WitnessGaussianPair.lean)

## An obstruction for the whole class 73

A Gaussian root of norm `73m²` for a primitive triangle has `7∤m`.
Indeed, `r²+s²=0 mod 7` would force both `r` and `s` to vanish
modulo 7 and both triangle legs to be divisible by 7. The norm
`73m²` is then a nonzero nonsquare modulo 7. For such a norm,
both normalized legs `(r²-s²)/(r²+s²)` and `2rs/(r²+s²)` are
`±2 mod 7`. The two normalized corner offsets are therefore
`±4 mod 7`. In each opposite pair one normalized corner value
is `5 mod 7` and is a nonsquare. Thus this class has at most two
square corners and cannot give a complete square at any height.
The proof applies to any pair with nonzero nonsquare norms
modulo 7 and a square center product. Class 137 has square
residue 4 and passes this particular obstruction. [Kernel proof](../lean/MagicSquareResearch/WitnessGaussianPair.lean)

## Finite searches

Pairs are unordered modulo swapping the triangles together with
their axes. The enumeration takes `m≤n` and uses lexicographic
order on the triples when `m=n`. A pair is rejected if the two
hypotenuses share a prime `5 mod 8`. This is equivalent to
`gcd(bad(m),bad(n))=1`, where `bad(x)` is the product of those
prime divisors of `x`. The script removes collisions by testing
`A≠B`, `A≠2B`, and `B≠2A`, and also checks `A+B<e²`.

The four corner integers are filtered individually by square
residues modulo `20160=64·9·5·7`, followed by exact integer
square roots. Every square passes the residue test. The scope
includes every generated pair in the stated bounds, with the
common-prime and collision exclusions shown below.

| `s` | Scope | Raw pairs | Common-prime rejects | Degenerate | Nondegenerate | 5 squares | 6 squares |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 73 | `2≤m≤n≤4096` | 828828 | 116907 | 309 | 711612 | 711557 | 55 |
| 137 | `1≤m≤n≤4096` | 837865 | 117145 | 312 | 720408 | 720360 | 48 |

The class-73 scope excludes `(55,48,73)`. The first run had
included `m=1` before the scope correction. Only the affected
block was repeated. Neither final scope contains hypotenuse 113
or 289. The maxima of six squares are computational results
for these finite ranges. [Search script](../evidence/witness/gaussian_pair.py) · [Counts and replay](../evidence/witness/gaussian_pair_summary.log)

Each retained certificate now includes the exact integer $J=3m^4-6(A^2+B^2)m^2-(A^2-B^2)^2$ for the central entry $m=e^2$ and the two physical corner offsets $A,B$. The diagnostics for an extension to a full primitive board record the line characters, root prime restrictions, local square tests and any unresolved cofactors. Conditions for eight primitive progressions are evaluated only under that hypothesis. The two archived maximizing records below were regenerated at their recorded parameters. [Record writer](../evidence/witness/gaussian_pair.py) · [Archived records](../evidence/witness/gaussian_pair_summary.log)

## Replayed maximizing samples

The selection takes the least center root among maximizing
pairs. For class 73, `(m,n)=(5,29)` gives primitive triangles
`(767,1656,1825)` and `(44232,42575,61393)`, with `e=10585`.
The extra square corner is `e²-B=6445²`, and the eight sums
are `336126675`.

For class 137, `(m,n)=(1,109)` gives `(105,88,137)` and
`(734672,1452465,1627697)`, with `e=14933`. The grid entries
are as follows.

```text
300135049   18037009  350811409
273670849  222994489  172318129
 95177569  427951969  145853929
```

The square roots in their positions are

```text
    .    4247      .
16543   14933  13127
    .   20687  12077
```

The extra square corner is `e²-A=12077²`. All eight sums are
`668983467`. The replay reconstructs both pairs independently from
Euclidean roots and verifies every cell with integer square root.
Lean 4.33.1 certifies the two primitive triangle inputs, six labeled
squares, three nonsquares, all nine distinct positive values, and
all eight line sums. The axiom audit reports only `propext`,
`Classical.choice`, and `Quot.sound` across the results.
[Samples](../lean/MagicSquareResearch/WitnessGaussianPairSamples.lean) · [Replay](../evidence/witness/gaussian_pair_summary.py) · [Core audit](../evidence/witness/gaussian_pair_lean.log) · [Sample audit](../evidence/witness/gaussian_pair_samples_lean.log)
