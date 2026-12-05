# Dyadic restrictions on a secant of a positive square box

Let `Box u v` hold with `u,v>0` and `u+v<1`. Taking the positive
square roots of the three products of the paired cells gives
`l²=(1−u)²−v²`, `m²=1−v²`, and `r²=(1+u)²−v²`.
Put `k=(r−m)/(l−m)`, `a=ord₂(u)`, and `b=ord₂(v)`.

The valuation cases and their consequences are

| `ord₂(r−m)` | `ord₂(l−m)` | Consequence |
| --- | --- | --- |
| 1 | `a` | `ord₂(k)=1−a` |
| `a` | 1 | `ord₂(k)=a−1` |
| 1 | 1 | `ord₂(k)=0` and `ord₂(k−1)=a` |
| `a` | `a` | `ord₂(k)=0` and `ord₂(k+1)=a+2b` |

In particular `ord₂(k)≠±1`. A unit secant is congruent to `1`
or `−1` modulo 8, since `a,b≥3`. Congruences here use the reduced
fraction of `k` with its odd denominator inverted.

## Proof

From `x²=1+u` and `y²=1−u` we have `x²+y²=2`.
Unequal valuations would make the valuation of the sum even. For equal
valuations, `x/y` is a unit. The square of a rational dyadic unit is
1 modulo 8 by squaring its odd numerator and denominator. Thus
`ord₂((x/y)²+1)=1`, so `ord₂(y)=ord₂(x)=0` and
`a=ord₂(x²−1)≥3`. The two axial cells for `v` give `b≥3`
by the same argument. The constant term in each product square for
`l,m,r` is a unit and the perturbation from `v²` has positive
valuation. Hence the three roots are units.

The identities
```text
(r−m)(r+m) = u(2+u),
(l−m)(l+m) = −u(2−u)
```
give valuation `a+1` for both products. The sums of the two factors
are `2r` and `2l`, both of valuation 1. In each pair the valuations
are distinct, since equal valuations would both exceed 1 and force the
sum to have valuation greater than 1. The unequal-valuation sum rule
therefore gives minimum 1 and maximum `a`.

If both differences have valuation 1, the sums `r+m,l+m` have
valuation `a`. Writing `r+l=−2m+(r+m)+(l+m)` gives valuation 1,
and `(r−l)(r+l)=4u` gives `ord₂(r−l)=a+1`. Dividing by `l−m`
yields `ord₂(k−1)=a`.

If both differences have valuation `a`, set
`S=(r−m)+(l−m)`, `D=rl−(m²−u²)`, and `T=rl+(m²−u²)`.
The identities
```text
S(r+l+2m) = 2D,
D T = −4u²v²
```
show that `S,D,T` are nonzero. We have `ord₂(S)≥a` and
`ord₂(r+l+2m)=ord₂(4m+S)=2`, so `ord₂(D)=ord₂(S)+1`.
Since `m²−u²` is a unit and `T=2(m²−u²)+D`, we have
`ord₂(T)=1`. The second identity now gives
`ord₂(S)=2a+2b`. Dividing by `l−m` gives `ord₂(k+1)=a+2b`.

## Lean

`MagicSquareSecantDyadic.box_secant` constructs the positive roots from
`Box u v`. For any such roots, `box_secant_law` gives the valuation
law and excludes both 1 and −1 as valuations of the secant.
`unit_secant_mod_eight`, with the bounds from `box_offset_valuations`,
gives the congruence directly on its reduced numerator and denominator
in `ZMod 8`. Lean 4.33.1 reports only `propext`, `Classical.choice`,
and `Quot.sound`. [Formal proof](../lean/MagicSquareResearch/SecantDyadic.lean) · [Kernel audit](../evidence/logs/SecantDyadic.log)

