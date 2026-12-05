# Elliptic orbits of the fixed-slope quartic

Fix a reduced positive slope `z=A/B` with `A²+B²=H²`. On
`W²=x⁴+z²` use the integral elliptic curve and point

```text
E: Y²=X³+(AB)²X
X=B²x², Y=B³xW, P=(B²,B²H).
```

The affine duplication formula gives `X(2P)=(B²-A²)²/(4H²)`.
For the chosen primitive triangles `A` is even and `B,H` are odd,
so this abscissa has valuation −2 at 2. Hence `P` has infinite
order by Lutz–Nagell. The first 2-descent character on `E` is
`[X]` away from `(0,0)` and has value `[(AB)²]=1` there.
It sends `P` to 1, so every nonzero multiple has square abscissa
and recovers `x=√X/B` and `W=Y/(B³x)`. For positive multiples
the abscissae are distinct, since equal abscissae imply equal or
opposite elliptic points. Thus the rational slopes `q=x²/z=X/(AB)`
from the orbit have unbounded primitive hypotenuse. The equality
of curve coordinates and the duplication formula are checked in
Lean. The descent homomorphism and Lutz–Nagell are classical inputs.
[Lean](../lean/MagicSquareResearch/WitnessQuarticOrbit.lean) · [Elliptic curve arithmetic](https://doi.org/10.1007/978-0-387-09494-6)

## Square tests and symmetry

For `x>0` and `x≠1,z`, take `y=(z+x)/(z-x)` in the rational
two-parameter criterion. Multiplying its forms by `(z-x)²`
gives the following factors.

```text
C = 2(1+x²)(z²+x²)          D = 8x²z
C+A' = 4x²(1+z²)           C-A' = 4(x⁴+z²)
A' = 2(x²-1)(z²-x²)
```

The seed and elliptic lift supply the two `A'` corner squares.
A full lift requires `C` and `C±D` square. Negation of the elliptic
point preserves `x`. Translation by `T=(0,0)` sends `X` to
`(AB)²/X` and `x` to `z/x`. It scales `C`, `D`, and `A'` by
`(z/x²)²` and exchanges `x=1` with `x=z`. The same square tests
therefore cover `nP`, `-nP`, and their translates by `T`. Multiples
with `|n|=1` give an entire zero offset axis. The replay omits the
reserved primitive triangle `(161,240,289)` in either parameter,
allowing signs, reciprocal parameters and exchanged legs.
[Rational criterion](../lean/MagicSquareResearch/RationalCornerTests.lean) · [Replay](../evidence/witness/quartic_orbit.py)

## Uniform obstruction for even multiples

On the integral model, `2P` lies in the formal group over `ℚ₂`,
since its abscissa has negative valuation. That group is closed
under multiplication by integers for an integral Weierstrass
equation. Every nonzero even multiple has negative abscissa
valuation and hence `x=m/n` in lowest terms with `m` odd, `n` even.
On multiplying `C` by `(Bn²)²`, the resulting integer is

```text
C_h = 2(m²+n²)(A²n²+B²m²) ≡ 2 mod 4.
```

It is a nonsquare. The same applies after the torsion translation
by the square-scaling identity. The kernel checks the mod-4
certificate and the arithmetic formulas. The formal group gives
the closure statement for the entire even suborbit.
[Kernel arithmetic](../lean/MagicSquareResearch/WitnessQuarticOrbit.lean) · [Formal group](https://doi.org/10.1007/978-0-387-09494-6)

## Local controls and the finite run

The seed `x=1` gives `W²=1+z²`, `C=4(1+z²)`, and `C±D=4(z±1)²`.
All four squares are nonzero. Near this seed they remain squares
over each `ℚ_p`, and there are nearby nondegenerate points. In
particular a necessary test that keeps only residues of an axis
does not force a global point onto that axis. In the good odd
reductions the finite orbit tests each square residue, allowing
zero, and records the regular unit cases separately. A pole is
tested on the infinity chart, where `C/x⁴` and `(C±D)/x⁴` reduce
to 2. We selected `20/21` and `36/77` from five scouted fibers,
each with both regular unit reductions and local survivors in
the intended range. [Scout](../evidence/witness/quartic_orbit_scout.log)

For `20/21`, the actual point `3P` gives `x=1343919/1481843` and
a second slope of primitive hypotenuse `58028338062269`. Modulo 23
its `x²` and `z` are both 13, with `x²` distinct from `0,1,z²`.
The three tests reduce to the nonzero squares `13,8,18`. For
`36/77`, the actual point `9P` passes all three tests in `ℚ₂` and
the necessary residue tests at the good primes in `7≤p≤31`. Its
regular unit reductions include 23, 67, and 71. Its second slope
has a 536-bit primitive hypotenuse. All three global values of
each control are nonsquares.

The exact range was `2≤n≤24` on each of `20/21` and `36/77`. All
46 points were noncolliding and their second slopes had primitive
hypotenuse greater than `2²⁰`. Each point failed each of `C`,
`C+D`, and `C-D`. The exact rational kernel certificates cover both
ranges and the displayed residue control at 23. The wider local
scout and the noncollision and height counts are checked by the
integer-arithmetic replay.
[Orbit log](../evidence/witness/quartic_orbit.log) · [Kernel audit](../evidence/witness/quartic_orbit_lean.log)
