# Abel's identity on the split Cantor chart

Let `g=xD(x)` be the monic quintic. For a varying polynomial `W` of degree at most three, set `F=g−W²`. Suppose the finite roots of `F` are distinct and split, and that `yᵢ=W(xᵢ)≠0`. The curve equation and the graph equation give
[
  F'(x_i)\dot x_i=2y_i\dot W(x_i).
]
Here the dot on `W` differentiates its coefficients and the prime differentiates in the polynomial variable. The identity follows by the chain rule for derivations, which differentiates both the coefficients and the evaluation point.

For `F=c∏(X−xᵢ)` and `deg A<N`, where `N` is the number of roots, Lagrange interpolation gives
[
  \sum_i\frac{A(x_i)}{F'(x_i)}=\frac{[X^{N-1}]A}{c}.
]
It applies with `A=Xʲ·dot W` for `j=0,1`. When the coefficient of `X³` in `W` is nonzero, the divisor polynomial has degree six and its leading coefficient is the negative of that coefficient squared. Both traces vanish, because the two numerators have degrees at most three and four. The formula applies to the actual varying leading coefficient at each parameter.

On a degree-five fibre the leading coefficient is 1. The finite trace for the first differential is zero, and the finite trace for the second is `dot W₃`. If the family has degree two throughout, that coefficient is identically zero. If the cubic coefficient crosses zero, put `v=1/x`, `w=y/x³`. The reciprocal graph is `w=W₃+W₂v+W₁v²+W₀v³`. At the crossing, the reciprocal equation has a simple root at `v=0`, and the two equations yield `dot v=0` and `dot w=dot W₃`. The regular local contributions at infinity are zero for the first differential and `−dot W₃` for the second. They cancel the finite traces. The formal orders also account for the pole divisor of `y−W(x)`: `v³` has order six and `w-v³W(1/v)` has order zero in the cubic case and one at the degree-five fibre.

For a split formal family, apply the trace in the fraction field of the parameter power-series ring. For each normalized local primitive, its derivative satisfies the individual pullback equation. Once the degree is low enough, the sum of those derivatives vanishes and the sum of the constant coefficients is zero. Formal series are determined by those two data in characteristic zero, so the sum of the primitives is zero. Conjugating the two complement points reverses their primitives, giving the Cantor addition identity for a disjoint partition of the input and complement roots.

## Remaining geometric input

The formal result takes the moving root series and the individual pullbacks as inputs. To use it for the rational Jacobian calculation, one must construct the relevant analytic Cantor charts, identify the formal series with the local primitives and show the addition and change of charts needed for the divisor classes in the calculation. The passage through infinity above supplies the trace and pole orders at that fibre. A global pairing still needs the passage to the Jacobian reduction kernel and comparison with the Abel–Jacobi class of a point minus its rational disk center. The arithmetic rank and logarithm direction are supplied separately.
