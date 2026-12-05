# The half-angle condition on the mixed positive branch

For the high projections `a` and `a+b`, keep the actual witnesses `r,t` of the high-pair equation and the positive quartic square. Each physical Gaussian word supplies a rational unit half-angle. If the projection theorem has forgotten the real parts `X,Y`, its circle and high-pair equations give
`(r+a(a+b))²=X²Y²`. Either choice of sign gives a product of the two phases after at most one real-part reflection. Negation and conjugation preserve rational unit squares. In particular, the layout change `negHighRight` takes `(r,t)` to `(-r,t)` and swaps the two coordinates of a rational half-angle. Writing `r=A²−B²`, `t=2AB`, `A²+B²=1` gives `u=t/(1+r)=B/A` and `1+u²=(1/A)²`.

`balanced_layout_mixed_curve` takes the refined physical layout and covers both orders of all four corner/edge placements. It yields `u≠0`, `u²≠1`, `y²=D(u²)` and `s²=1+u²` at the same parameter, where
`D(x)=x⁴−16x³+126x²+80x+1`.

## Quotients over the common abscissa

At `x=u²`, the three simultaneous square tests are `x`, `1+x`, and `D(x)`. The single and paired products involving only `x` and `1+x` give genus zero. The elliptic quotient `y²=D(x)` is already known to have Jacobian rank one. The three genus-two quotients are

- `v²=xD(x)` with `v=uy`.
- `v²=(1+x)D(x)` with `v=sy`.
- `v²=x(1+x)D(x)` with `v=usy`.

The last two use the half-angle condition. The polynomial `D` is squarefree with discriminant `−2²⁵·3³·37`. Its constant and leading coefficients are 1, and neither of its only candidate rational roots ±1 vanishes. Each genus-two branch locus therefore has exactly two rational points. Use `z=x`, `z=x+1`, and `z=x/(x+1)`, respectively, to place those points at zero and infinity.

A rational involution of the base respecting that pair is either `z↦−z` or `z↦k/z`. In each chart the remaining branch quartic `az⁴+bz³+cz²+dz+e` has `b,c≠0`. The first involution would force `b=0`. The reciprocal involution would require `k=d/b` and `ak²=e` by coefficient comparison. The candidates are `−5`, `56/5`, and `−19/8`, and all three fail the second equality. Thus none of these curves admits a degree-two map over ℚ to an elliptic curve.

## A rank lower bound for each new Jacobian

For the two new quotients the PARI character polynomials at good primes give the following Jacobian orders.

| Quotient | 5 | 7 | 11 | 13 |
| --- | ---: | ---: | ---: | ---: |
| `(1+x)D(x)` | 60 | 56 | 136 | 136 |
| `x(1+x)D(x)` | 28 | 40 | 80 | 168 |

Prime-to-residue-characteristic torsion injects under reduction. These counts bound the rational torsion orders by 4, including the primary parts at 5 and 7. Both new quotients have a monic quintic chart with a rational non-Weierstrass point. For the first take `(x,v)=(0,1)`. For the second set `z=x/(x+1)`, `w=(1-z)³v`, and take `(z,w)=(1,1)` on `w²=z(1-z)⁴D(z/(1-z))`. The quintic in that second chart has leading coefficient 64, so it can also be made monic by scaling the ordinate by 8.

In either quintic chart, if the class of the point minus infinity had order dividing 4, a function with divisor `4P−4∞` would lie in the span of `1,z,z²`, using the pole orders 2 and 5 of the affine coordinates. Such a function also vanishes at the distinct hyperelliptic conjugate of `P`. Each new Jacobian therefore has rank at least one. The exact ranks of those two Jacobians remain open here. The first quintic determines the simultaneous test: the only rational abscissa with all three squares is zero. [Two-disk argument](MixedGenusTwo.md) · [Kernel theorem](../lean/MagicSquareResearch/MixedGenusTwoComplete.lean)
