# The two analytic disks at seven

The coefficients of the differential lie in `ℤ₇`. For `‖q‖≤1/7`, the term of degree `n+2` in its primitive has norm at most `‖q‖²(3/7)^n`. The bound uses `‖j⁻¹‖₇=7^{v₇(j)}≤j` for positive integers `j`, with the sharper unit bound at `j=2`. Hence the tail is summable. The ultrametric inequality bounds every finite partial sum by `‖q‖²`, so the same bound holds for the sum. A unit linear term has norm `‖q‖`, giving `‖primitive(c,q)‖=‖q‖` throughout the disk.

For a polynomial `G` over the coefficient ring with `G(0)=0` and `G'(0)=1`, the formal inverse under substitution gives the coordinate `x(q)` satisfying `G(x(q))=q²`. Differentiating this identity and inverting `G'(x(q))` as an integral formal series gives the pullback coefficient
[
  W(q)=\frac{a+b x(q)}{G'(x(q))}.
]
It satisfies `W(0)=a` and `(2q)W(q)=(a+b x(q))x'(q)` as formal series. On the maximal-ideal disk, evaluation of the series converges and the formal coordinate evaluates to the unique small root, by Hensel's lemma.

At the affine center use `q=y` and `G(x)=xD(x)`. At infinity use `v=1/x` and `q=y/x³`. Its equation and the transformed differential are
[
  q^2=v(1-16v+126v^2+80v^3+v^4),
  \qquad \omega=-\frac{(b+av)\,dv}{2q}.
]
The two local coefficients are therefore `a` and `−b`. The reciprocal parameter differs from `z=x²/y` by multiplication by `1−16v+126v²+80v³+v⁴`, whose constant coefficient is 1. The rational-point lemmas show that the two divisibility tests in `MixedGenusTwo.DiskUniqueness` put exactly the required parameters in `‖q‖≤1/7`. In the first case `q=0` forces `x=0`. In the second case the reciprocal parameter is nonzero for every rational point on the original affine chart.

## Remaining input to DiskUniqueness

`disk_uniqueness_of_primitive_vanishing` takes the two unit-leading local forms and the vanishing of their normalized primitives on the corresponding rational points. Those vanishing premises require the Abel–Jacobi map, the abelian logarithm on the reduction kernel and its pairing with the invariant differentials. In particular the rank-one and logarithm-direction arguments in the existing note must supply one common annihilator with both coefficients units. The value of that pairing on a point minus its rational disk center must then agree with the primitive of the pulled-back form in the chosen coordinate, with constant term zero. These Jacobian and integration identifications remain outside these Lean modules.
