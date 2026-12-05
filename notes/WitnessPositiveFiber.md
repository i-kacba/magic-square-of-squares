# A positive-rank fixed-offset experiment

Fix `z=2184/7225` and `w=6887/7225`, from the primitive triangle
`(13,84,85)` by doubling its rational circle angle. Thus `z²+w²=1`,
`1+z=(97/85)²` and `1-z=(71/85)²`. Write `A=2184`, `B=7225`,
`M=6887`. The integral model `V²=U(U-A²)(U-B²)` has rank 1 and
torsion `C₄ × C₂` by PARI. One generator of the tested cyclic
subgroup has the following coordinates.

```text
P.U = 50851423909827450/57501889
P.V = 11093503971748568409953550/436036824287
```

PARI saturation through 19 returns the same point. Its double has
nonintegral short-model abscissa `9U(2P)-3(A²+B²)`, which proves
infinite order by Lutz–Nagell. The reported saturation bound concerns
the index of the tested subgroup in the free rank-one group.
[PARI and exact run](../evidence/witness/positive_fiber.log) · [Lean](../lean/MagicSquareResearch/WitnessPositiveFiber.lean)

## Square-hypotenuse coset test

**Hypothesis tested.** In this rank-one fiber, a noncolliding lift with
square first hypotenuse and opposite leg parity can occur in the odd
free Mordell–Weil class. The following restriction rules it out in
that class and in both order-four shifts of the even free class.

Normalize to `X=U/B²`, `Y=V/B³` and write
`D=X²-2z²X+z²`, `N=X²-2X+z²`. For a point off the torsion locus use
the circle `(x,y)=(N/D,2wY/D)` up to signs. The primitive rational
parameter is `y/(1+x)=wX/Y=m/n`, taken before the absolute values.
Since the even leg of the fixed triangle is in the `z` position,
opposite leg parity means that `x` has odd reduced numerator. This
forces `m,n` to have different parity and the first hypotenuse is
`H=m²+n²`. For odd `m,n`, the common factor 2 cancels and the reduced
numerator of `x` is even.

```text
XD = Y²+(wX)² = (Y/n)² H.
```

The two prescribed corner squares `1±xz` require `D` square. A
square `H` therefore requires square `X`. The standard first
2-descent character on the integral model sends a finite point
with `U≠0` to `[U]` in `ℚ*/ℚ*²`. It is trivial on all 2-torsion.
At `(0,0)` the extended value is `[A²B²]=1`. Each order-four
point has class 2, since its normalized abscissa is `1±w` and
`1+w=2(84/85)²`, `1-w=2(13/85)²`. The seed has odd valuation
at 13, which prevents either `[P.U]=1` or `[P.U]=2`. It
represents the odd free class because every point of even free
coefficient has character in `{1,2}`. Rank 1 then gives
`ker([U])=2E(ℚ)+E[2](ℚ)`. Hence square hypotenuse, opposite
parity and the prescribed corner pair leave one of four cosets of
this subgroup. This reasoning uses the standard 2-descent
homomorphism and the PARI rank and torsion results.
[Kernel arithmetic](../lean/MagicSquareResearch/WitnessPositiveFiber.lean) · [Elliptic descent](https://doi.org/10.1007/978-3-319-18588-0)

## Exact orbit

Replay with `python3 -B witness/positive_fiber.py`.

The replay checks `nP+T` for `1≤n≤8` and all eight torsion
points, using exact fractions for all square tests. The two
representatives for each `n` are `nP` and `nP+T₄`, where `T₄`
has normalized coordinates `(1+w,w(1+w))` and `2T₄=(1,0)`.
Translations by `E[2]` give the same absolute recovered legs
because `U₂=X(2Q)` determines their squares
`(U₂-1)/(U₂-z²)` and `w²/(U₂-z²)`. The program checks these
equalities of recovered legs for all 64 points. Negation preserves
the recovered absolute values, giving the same tests for negative
multiples. Torsion alone gives the axes `(1,0)` or `(0,1)` and
collisions. All 16 representatives are positive and noncolliding,
eight have opposite leg parity, and zero pass any of `H` square,
`D` square, `1+yw` square or `1-yw` square. The concrete control
`P+T₄` gives the primitive first triangle

```text
(201438886856713629, 378068168169283900, 428384365868958629).
```

Its legs have the prescribed parity and the kernel verifies
its noncollision and failed square tests. The finite certificates
cover the full 16 representative range and their audit lists
`propext`, `Classical.choice` and `Quot.sound` only.
[Replay](../evidence/witness/positive_fiber.py) · [Kernel audit](../evidence/witness/positive_fiber_lean.log)

## Equations in the surviving coset

For `c=Y/X` the circle can be written as
`x=|c²-w²|/(c²+w²)`, `y=2w|c|/(c²+w²)`. The square conditions
in the square-hypotenuse branch reduce to five quadratics in `c`.

```text
c²+(1-z)²                   c²+w²                   c²+(1+z)²
c²+w²-2w²c                  c²+w²+2w²c

All five must be rational squares.
```

Indeed, square `c²+w²` means `1+(c/w)²` is square. Writing
`c/w=m/n` in lowest terms gives `m²+n²` an integer square. This
forces opposite parity modulo 4 and gives square hypotenuse `H`.
For signed `x=(c²-w²)/(c²+w²)`, multiplying `1±xz` by `c²+w²`
gives `(1±z)(c²+(1∓z)²)`, and the two `1±yw` tests give the last
two quadratics up to signs. The positivity and collision tests
still apply to the reconstructed pair. In the first three tests,
scaling by `B²` gives the four linear factors `J`, `J+S`, `J+L`,
`J+F` in `J=(Bc)²`, where `S=(B-A)²`, `L=M²`, `F=(B+A)²`.
The triple-product elliptic ranks are 1, 1, 1 and 3, in the
order `(0,S,L)`, `(0,S,F)`, `(0,L,F)`, `(S,L,F)`. The four-factor
quotient becomes the last triple-product curve under `J=L²/K`,
using `SF=L²`. This yields a positive-rank quotient in each case.
[Forward square identities](../lean/MagicSquareResearch/WitnessPositiveFiber.lean) · [Rank output](../evidence/witness/positive_fiber.log)
