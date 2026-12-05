# Local sieve for the fixed edge 24/25

The starting list has 6912 positive square-class tuples `d=(d0,d1,d2,d3)`.
Write `T=m/n` in lowest terms. The two quadrics are equivalent to the
four equations

```text
5049n-m = d0 k0²,  m+2499n = d1 k1²,
m+99n   = d2 k2²,  m-49n   = d3 k3².
```

Each cover projects to the same genus-one quartic
`W²=(5049-T)(T+2499)(T+99)(T-49)`. The reduction also requires
`y²=T(T+51)(T+4851)` and three individual square tests.

## Local completeness for the two quadrics and the cubic

For each prime `p`, use both primitive projective charts `(m:n)=(t:1)`
and `(1:s)` with `p|s` on the second chart. A common unit multiplier
contributes one common unit square class to the four linear factors.
Use both unit classes at odd `p` and all four odd residues modulo 8 at 2.
The cubic condition is homogeneous of degree four after clearing its
denominator, so common unit scaling leaves its square class unchanged.

Let `D` be the largest valuation of a difference between the seven
distinct finite branch roots `5049,-2499,-99,49,0,-51,-4851`. In the first
chart enumerate residues modulo `p^(D+e)`, with `e=1` at odd primes and
`e=3` at 2. A factor of valuation at most `D` has its square class
determined in that ball. At most one factor can have greater valuation.
For that factor the possibilities are exactly the square classes
compatible with the known residue of the factor. Every such class can
be realized inside the ball by varying the coordinate. In the second
chart the finite branch factors are all units and only the factor `s`
can have undetermined valuation. This treats singular residue branches
and the locus `p|n` as well as ordinary affine residues.

The primes of bad reduction are `2,3,5,7,11,13,17,37`. At a good prime
the projective four-factor cover is smooth of genus one. Adding the
cubic square condition gives a smooth cover with degree 16 and eight
branch points of inertia order 2, hence genus 17. Hasse–Weil supplies
a nonsingular point for both covers at every prime greater than 1156.
At a good prime the square classes `d_i` are units. A projective point
can be represented by primitive `(m,n)`, since the four factor lifts
can be made integral with at least one unit coordinate. Smooth lifting
gives local points, and the real place permits any `49<T<5049`.
The arithmetic run checks all 191 primes at most 1156. It leaves 24
classes for the two quadrics, and the additional cubic condition has
the same 24 survivors. [Local sieve](../evidence/witness/edge_sieve.py) · [Run](../evidence/witness/edge_sieve.log)

## Individual square checks and kernel certificate

Set `Y=n²y`, which is integral when the cubic ordinate is rational.
Write

```text
A=m²-247401n²,
B=(m+51n)²+244800n²,
C=(m+4851n)²-23284800n².
```

For a nonzero full lift the following are integer squares.

```text
Y(50Y+A),   2Y(52Y+B),   2Y(148Y+C).
```

Indeed the paired roots are the absolute values of `A/(2Y)`, `B/(2Y)`,
and `C/(2Y)`. Changing a root sign does not change admissibility of a
sum test, since its two signed versions multiply to `4V²` or `V²`.
Clearing denominators then gives the three displayed squares.

The additional finite residue checks leave exactly these tuples.

```text
(2, 13, 37, 962)
(15, 42, 2, 35)
(935, 238, 22, 35)
(539682, 1887, 143, 2)
```

The modular certificate uses only `64,9,5,169,1369,23`. The corresponding
counts, starting from 6912, are `432,162,56,18,8,4`. The kernel checks
the residue tables by verifying every square root index, every
representative times a square, and both charts. It then verifies the
finite filter of all tuples. `four_classes_cover_every_lift` states
necessity for every rational `V` in range satisfying all six square
conditions. The individual tests provide necessary finite congruences.
[Integral model](../lean/MagicSquareResearch/WitnessEdgeSieve.lean) · [Modular proof](../lean/MagicSquareResearch/WitnessEdgeSieveLocal.lean) · [Final theorem](../lean/MagicSquareResearch/WitnessEdgeSieveFinal.lean) · [Certificate generator](../evidence/witness/edge_sieve_certificate.py)

## Rational points on the remaining covers

The control `V=±24` occurs at `T=189` in `(15,42,2,35)` and at `T=1309`
in `(935,238,22,35)`. Both give a repeated center value at a corner.
To look for new points, the search enumerates `1<=k0,k3<=96` in each
of the four covers. It recovers `n=(d0 k0²+d3 k3²)/5000` and
`m=d3 k3²+49n`, requires positive integral `n` and `gcd(m,n)=1`, and
checks the other two factor equations exactly. It found only the two
controls. The other classes and larger projective coordinates remain
open. [Exact point search](../evidence/witness/edge_sieve.log)
