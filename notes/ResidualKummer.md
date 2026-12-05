# Residual squareclasses after one descent

Use the usual edge order
`A=e²(1−u−v)`, `B=e²(1−u+v)`, `C=e²(1+u−v)`,
`D=e²(1+u+v)`. Let `A=d₁a²`, `B=d₁b²`, `C=d₂c²`,
`D=d₂h²` with positive squarefree integers `d₁,d₂`.
The ordinary corner roots `r,s,t,w` satisfy
```text
A+B=2r²     C+D=2s²
A+C=2t²     B+D=2w²
A+D=B+C=2e²
```
Primitivity means that no prime divides all nine coordinates
`e,r,s,t,w,a,b,c,h`. In particular the normalization includes the
four roots of the twisted squares.

For normalized positive rational data, a square product of two edges
gives them the same squareclass. Choose the positive squarefree integer
representative by taking the squarefree part of the product of the
reduced numerator and denominator of the first edge in each pair.

Take the least positive common scale `e` clearing the denominators of
the four ordinary corner roots. Each edge scaled by `e²` is then an
integer by the reconstruction identities below. If a scaled edge `X`
has the form `d*s²` over the rationals with squarefree `d`,
`class_dvd` gives `X=d*k` with `k` integral. Now `k=s²`, and a rational
square root of an integer is integral. Taking its absolute value
provides the positive twisted root. If a prime divided `e` and the
four scaled ordinary roots, dividing those five numbers by the prime
would contradict leastness of `e`. This gives the required primitivity
of all nine roots. The normalization recovers `v` exactly and recovers
the positive root of `1−u²` as `rs/e²`.

## Parity, coprimality and quadratic residues

Adding the equations gives `r²+s²=t²+w²=2e²`. Solving the linear
system also gives
`A=r²+t²−e²`, `B=r²+w²−e²`, `C=s²+t²−e²` and
`D=s²+w²−e²`. If a prime divides the five ordinary roots it follows
that its square divides each of the four edge entries. Squarefreeness
then forces it to divide the four twisted roots, contradicting
primitivity.

The two ordinary opposite-pair equations modulo 4 give the parity of
each ordinary corner root as that of `e`. Thus `e` must be odd.
The reconstruction identities then give `A,B,C,D≡1 mod 8`.
In particular `d₁,d₂` are odd. If `p` divides `d₁` and `e`,
the two opposite edge equations force all edges to vanish mod `p`.
The four doubled-square equations make all four ordinary corner roots
vanish as well, since `p` is odd. This contradicts primitivity.
The same reasoning applies to `d₂`. A common prime of `d₁,d₂`
would divide the center by the opposite edge equations. Hence
`gcd(d₁,d₂)=gcd(d₁d₂,e)=1`.

For `p|d₁`, we have `r=0` and `C=D=2e²` modulo `p`.
Thus `s²=2e²`, so 2 is a square modulo `p` with witness `s/e`.
Also `d₂c²=s²` there and `c≠0`, so `d₂` is a square with
witness `s/c`. Finally `2d₁r²=(d₁a)²+(d₁b)²` has odd
`p`-valuation, since `p` is odd and `d₁` squarefree. The
sum-of-two-squares criterion excludes `p≡3 mod 4`, so `−1` is a
square as well. The two supplementary laws give `p≡1 mod 8`.
Interchanging the groups gives the corresponding conclusions for
`p|d₂`.

## Support in the normalized coordinates

Since `d₁` is odd and squarefree, `d₁ | 2r²` implies
`d₁ | r`. Likewise `d₂ | s`. The two differences
`B−A=D−C=2e²v` are divisible by `d₁` and `d₂` respectively.
Coprimality gives `d₁d₂ | B−A` and also `d₁d₂ | rs`.
The two classes are coprime to `2e`, so these divisibilities survive
in the following reduced numerators:
```text
d₁   | num(r/e)     = num(sqrt(1−u))
d₂   | num(s/e)     = num(sqrt(1+u))
d₁d₂ | num(v)
d₁d₂ | num(rs/e²)  = num(sqrt(1−u²))
```
Consequently the gcd of the last two numerators is divisible by
`d₁d₂`. If the gcd is 1, both classes are 1 and all four
edge entries are rational squares. Together with the five ordinary
squares this gives the full lift.

Every prime dividing `d₁d₂` has odd valuation in `v`. For `p|d₁`,
the valuations of `A,B` are odd, and the valuation of `2r²` is
even. From `B=2r²−A` and the unequal-valuation sum rule,
`ordₚ(B)=min(ordₚ(2r²),ordₚ(A))`. The odd value forces
`ordₚ(A)<ordₚ(2r²)`. Subtracting `A` once more gives
`ordₚ(B−A)=ordₚ(A)`, since `p` is odd. The denominator
`2e²` is a unit at `p`, so
`ordₚ(v)=1+2ordₚ(a)<2ordₚ(r)`. For `p|d₂`, the corresponding
formula is `ordₚ(v)=1+2ordₚ(c)<2ordₚ(s)`. Thus `d₁d₂`
divides the squarefree part of the reduced numerator of `v`.
The gcd test can use that squarefree part in place of the whole
numerator.

For each `p|e`, at least one of
the opposite ordinary pairs has a nonzero root mod `p`. The two
opposite edge pairs likewise cannot both vanish mod `p`, or all
four corner roots would vanish. The ordinary pair gives a square root
of `−1` by taking the ratio of its two roots. The edge pair gives
a square root of `−d₁d₂` by taking the ratio of its two twisted roots
and multiplying by `d₁`. These ratios also work modulo the full
prime-power divisor of `e²`, since the denominators are prime to
`p` and each opposite sum is exactly `2e²`. Multiplying the
two roots and applying the Chinese remainder theorem shows that
`d₁d₂` is a square modulo `e²`.

## Lean verification

`MagicSquareResidualNormalization.normalize` constructs the primitive
representation from the four rational corner squares and the two
paired products. It certifies the four scaled edges, the offset, and
the positive root product. `full_edges_of_gcd_one` gives the four
rational edge squares at gcd 1. `full_edges_of_even_common_valuation`
also suffices when every common prime congruent to 1 modulo 8 has even
valuation in the numerator of `v`. Equivalently, the gcd of the
squarefree part of the numerator of `v` and the numerator of the
root product has no prime divisor congruent to 1 modulo 8.
[Normalization and lifting](../lean/MagicSquareResearch/ResidualNormalization.lean) · [Kernel audit](../evidence/logs/ResidualNormalization.log)

`MagicSquareResidualKummer.Rep.certificate` gives parity, edge
congruences, both coprimality statements and all the primewise square
conditions. `normalized_support` and `normalized_support_gcd` carry
the divisibilities to the reduced rational numerators.
`prime_d₁_offset_valuation` and `prime_d₂_offset_valuation` give the
exact valuations. The Chinese remainder argument at the center is
given in prose. Both formal modules were checked with Lean 4.33.1
and depend only on `propext`, `Classical.choice`, and `Quot.sound`.
[Integral certificate](../lean/MagicSquareResearch/ResidualKummer.lean) · [Kernel audit](../evidence/logs/ResidualKummer.log)
