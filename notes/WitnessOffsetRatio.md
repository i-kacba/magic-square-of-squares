# Inverse search from two prescribed offsets

For a positive offset `d<1` with `1±d` rational squares, put
`p=(sqrt(1+d)+sqrt(1-d))/2` and `q=(sqrt(1+d)-sqrt(1-d))/2`.
Then `p²+q²=1` and `d=2pq`. Conversely these identities give
`1±d=(p±q)²`. If `a²+b²=h²` is the underlying primitive
triangle, then `d=2ab/h²` is in lowest terms. Its complementary
circle leg is `|a²-b²|/h²`. Thus the second triangle has square
hypotenuse and an even leg in the position of `z`.

## Exact inverse enumeration

The scope is `0<u<z<1`, with `u=A/U²` and `z=B/Z²` in lowest terms
and `U,Z<=262144`. Here `U,Z` are the primitive hypotenuses
generating the offsets, before squaring. They differ from the
hypotenuses `H,K` of the final triangle pair. All primitive
Euclidean parameters in range are enumerated and checked for
distinct normalized offsets. The reserved triangle is omitted
in either position of the final pair, including the second
offset `z=240/289`.

The quotient is reduced from `(A Z²)/(B U²)`. If the reduced
numerator and denominator of `x=u/z` are odd, the exponents
of 2 in `A` and `B` agree. If an odd prime has odd exponent
in `B` and does not divide `A`, then it stays to odd order in
the reduced denominator, because `gcd(B,Z)=1`. Thus square
denominator requires the smaller offset's numerator to contain
every such prime. The search indexes both conditions and then
checks the remaining quotient denominator exactly. When
`x=a/H`, it tests `H²-a²` by integer square root to find the
even leg. The common-prime and noncollision tests follow only
after this lift. [Necessary filters](../lean/MagicSquareResearch/WitnessOffsetRatio.lean) · [Search](../evidence/witness/offset_ratio.py)

| Stage | Count |
| --- | ---: |
| Distinct offsets before the reserved second offset is removed | 41711 |
| Ordered pairs `u<z` with the reserved second offset omitted | 869856890 |
| Pairs passing the indexed conditions | 175644 |
| Reduced square denominator and odd numerator | 101153 |
| Rational circle lifts of the quotient | 0 |

The last line leaves no eligible noncolliding grid in the stated
scope. If a lift had passed all filters, the four Gaussian edges,
the center, and `1±u` would have given seven square cells. The
remaining `1±yw` are the two other corners. The range and zero count
are computed by the four chunk runs. [Counts](../evidence/witness/offset_ratio_summary.log) · [Square completion criterion](../lean/MagicSquareResearch/WitnessOffsetRatio.lean)

## Named filter test

**Square denominator and odd numerator do not suffice.**
Take `u=840/1369` and `z=120/169`. The four square roots of the
prescribed values are `47/37`, `23/37`, `17/13`, and `7/13`
in the order `1+u,1-u,1+z,1-z`. The quotient is `1183/1369`,
with odd numerator and square denominator `37²`. The required
first leg square is `474672/1874161`, a rational nonsquare.
[Kernel counterexample](../lean/MagicSquareResearch/WitnessOffsetRatioFixed.lean)

## A fixed-offset curve and a complete obstruction for z=120/169

For a fixed `z` with `w²=1-z²`, consider `Y²=X(X-1)(X-z²)`.
Write

```text
N = X²-2X+z²,     D = X²-2z²X+z².
```

Then `(N/D,2wY/D)` lies on the unit circle when `D≠0`.
The identities `D±zN=(1±z)(X∓z)²` make the two square tests for
`u=zN/D` equivalent to the single square test for `D`, away from
the vanishing numerator case. The auxiliary seed search used
primitive Euclidean hypotenuses at most 65, with 24/25 and
240/289 omitted, and `0<X<=2` with denominators 1 or 2 in the
square-denominator coordinates of the integral model. It found
no nontorsion seed in those bounds. [Recovery](../lean/MagicSquareResearch/WitnessOffsetRatio.lean) · [Seed search](../evidence/witness/offset_ratio_elliptic_catalog.log)

For `z=120/169`, a ratio lift would yield a point on
`E: Y²=X(X-14400)(X-28561)` with square abscissa
`X=(169u)²` in `(0,14400)`. To see this, use
`p²=1-u²` and `q²=z²-u²`, and take `Y=169³ u p q`.

The standard 2-isogeny descent uses `a=-42961` and
`b=120²·169²` on `E`. Its companion has factors
`X(X+2401)(X+83521)`. The Kummer image on `E` contains class
2 from the point with `X=48672=2·156²`, and has only positive
signed squarefree classes supported on `2,3,5,13`. Excluding
`3,5,13,15,39,65,195` excludes every coset beyond `{1,2}`.
The companion has class `-1` from `X=-2401`. Its only other
candidate cosets modulo sign are `7,17,119`.

| Curve | Class representatives | Obstruction moduli in order |
| --- | --- | --- |
| `E` | `3,5,13,15,39,65,195` | `9,7,7,9,9,17,9` |
| Companion | `7,17,119` | `5,5,13` |

The local test is `N²=dM⁴+aM²L²+(b/d)L⁴`. Both projective charts
are exhaustive for coprime `M,L`, since one is a unit at the
prime power tested. The image sizes 2 and 2 give rank zero.
Good reductions at 11 and 19 have 8 and 24 points, bounding
the rational torsion order by 8. The known eight points have
abscissae `0,14400,28561,8450,48672` or are the point at infinity.
The only abscissa in `(0,14400)` is `8450=2·65²`, a nonsquare.
Thus no ratio lift exists at this fixed `z`, even before imposing
the square-hypotenuse and parity filters. [Standard elliptic descent and torsion](https://doi.org/10.1007/978-3-319-18588-0)

Lean 4.33.1 checks the local exclusions, the reduction counts,
the displayed torsion arithmetic, and the implication from the resulting
point list to the ratio obstruction. The rank formula and torsion
reduction theorem are used in the mathematical argument above.
The kernel audit of the stated Lean results reports only
`propext`, `Classical.choice`, and `Quot.sound`.
[Fixed-offset proof](../lean/MagicSquareResearch/WitnessOffsetRatioFixed.lean) · [Arithmetic log](../evidence/witness/offset_ratio_summary.log)
