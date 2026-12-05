# Effective enumeration from normalized offset numerators

For an opposite pair let `w=|d|/e²` in lowest terms, where `e²` is the central entry. In a full positive grid, `0<w<1` and both `1+w` and `1−w` are rational squares. Choose their positive roots `x>y`. The point `U=(x+y)/2, V=(x−y)/2` satisfies `U²+V²=1` and `w=2UV`. Its half-angle `t=V/(1+U)=m/n` in lowest terms satisfies `0<m<n` and

```text
w = 4 m n (n−m)(n+m) / (n²+m²)² .
```

If an odd prime dividing `m n (n−m)(n+m)` also divided `n²+m²`, reduction at that prime would give either a zero coordinate on both sides or `2m²=0` with `m` a unit. Thus every such prime occurs in the reduced numerator of `w`. The kernel checks the parametrization and both prime-divisibility steps. [Offset parameters](../lean/MagicSquareResearch/OffsetUnits.lean) · [Sum factor](../lean/MagicSquareResearch/SmoothOffset.lean)

## One prescribed support gives finiteness; two give an algorithm

Suppose the prime divisors of the numerator of one normalized offset lie in a **specified finite set** `S`. Both `m/n` and `(n−m)/n` are positive rational units outside `S∪{2}` and they sum to one. Solve this S-unit equation, substitute each first coordinate into the displayed formula, and test the reduced numerator. This gives an effective list of all allowed `w`. [Rational S-unit equation algorithm](https://doc.sagemath.org/html/en/reference/number_fields/sage/rings/number_field/S_unit_solver.html)

* With one such offset, there are only finitely many primitive full squares. At a fixed corner offset `w`, the other corner offset `v` gives a rational point on `Y²=(1−v²)((1−w)²−v²)((1+w)²−v²)` by multiplying the six other entries. At an edge offset `w`, take `v` to be the other signed edge offset. The two corner offsets are `(w±v)/2`, and the corresponding sextic uses the three lengths `1,2−w,2+w`. The denominator from the four half-offset factors is 16, a rational square. In both cases the six roots are distinct for `0<w<1`, so the genus-two curve has finitely many rational points by Faltings. Each pair of normalized coordinates determines at most one primitive grid in a specified orientation. This argument supplies finiteness at a single supported offset, with effectivity of the genus-two step still open in general. [Faltings](https://doi.org/10.1007/BF01388432) · [Primitive scale](../lean/MagicSquareResearch/DenominatorHeight.lean)
* With two distinct opposite pairs whose normalized numerators have support in `S`, the decision is effective. Enumerate both offsets as above. For each of the finitely many choices of signs and two indices, solve for the corner coordinates. Any two of `a,b,a+b,a−b` are independent linear forms. Test all nine rational entries for positivity, distinctness and squarehood. Clearing the denominators of their positive roots recovers the primitive integer grid. This also applies if the two pairs may vary with the grid. For the complete list of admissible S-unit parameters T, put L equal to the least common multiple of the reduced denominators of their offset values. Lean proves that the square of the primitive center root divides L. The proof uses the equality of this center square with the least common multiple of the denominators at any two different positions. [Effective bound given T](../lean/MagicSquareResearch/OffsetBound.lean) · [Audit](../evidence/logs/OffsetBound.log)
* A specified finite prime support for the slope denominator `den(j₁)` and for one normalized offset numerator is another effective input. The first S-unit equation gives all slopes, the second gives all values of the chosen offset. For a fixed admissible slope any signed nonzero offset fixes the remaining scale in the normalized grid. [Slope denominator](SlopeCurves.md)

These are conditional global reductions. No uniform set of primes has been established for the required numerators of arbitrary full grids. For every prime p, prescribed finite set of tested places and lower bound on the center, there is a positive, distinct primitive integer grid with all eight magic lines that passes all those local square tests, including the test at p, and has p in all four reduced offset numerators. This obstruction also holds at the fixed corner slope 1:11. [Local counterexample](../lean/MagicSquareResearch/OffsetLocal.lean) · [Audit](../evidence/logs/OffsetLocal.log)

## Support of cell roots

Fix a finite prime set $S$ containing 2. A root is supported on $S$ when all of its prime divisors belong to $S$. One supported center root suffices for finiteness by the four Gaussian units. One supported side midpoint of the magic square also suffices. It gives three units in $\mathbb Q(\sqrt2)$ from the progressions through the corresponding corner of the additive array. Neither one-root proof gives a height cutoff. [Center proof and uniform count](SupportTorus.md) · [Side midpoints, §2](../paper/Manuscript.pdf)

For two roots on one of the eight progressions of the additive array, support of their reduced ratio suffices for finiteness, with arbitrary common divisor. A quartic bounds the ratio and a genus-two curve gives finitely many transverse steps. If both original roots are supported on $S$, the normalized roots and transverse step are $S$-integral. A cubic then gives the explicit bound $2\log e\le V+\mathcal B(3,3V)$ with constants depending only on $S$. The same bound applies if at most two primes outside $S$ divide the nine roots, or if there are three and all divide $e$. In the latter case at least one of the four opposite pairs avoids all three primes. [Proof and constants, §2](../paper/Manuscript.pdf) · [Bérczes–Evertse–Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4)

## The support {2,3}

For `S={2,3}`, the reduced parameter must be `1/2` or `1/3`. If `m,n` have opposite parity, the coprime odd numbers `n−m,n+m` have no prime divisor other than 3, forcing `n−m=1` and `3 | n+m`. Neither `m` nor `n` is divisible by 3. They are powers of 2 and the odd one is 1, giving `(1,2)`. If both are odd, coprimality gives `m=1,n=3^k`. Then `n±1` are powers of 2 differing by 2, which gives `n=3`. Both parameters yield `24/25`. The two roots `7/5,1/5` show that this value occurs for a single opposite pair. [Classification and sharpness](../lean/MagicSquareResearch/SmoothOffset.lean) · [Audit](../evidence/logs/SmoothOffset.log)

The parametrization, the exact prime-support implication and the classification at `S={2,3}` are checked in Lean. The general effective enumeration invokes the S-unit algorithm, and the one-offset finiteness step invokes Faltings in prose. [Parameter audit](../evidence/logs/OffsetUnits.log)

## The value 24/25 cannot be a corner offset

Take the normalized corner `24/25` and let `v` be the other signed corner offset. The lower row of levels `1/25±v` and the central levels `1±v` are all positive squares. After multiplication by 25, the four numbers `1±V,25±V` are squares with `V=25v≠0`. Multiply their four roots by `V` to obtain a nonzero ordinate on

```text
y² = x(x−1)(x−625),     x=V² .
```

The change `x=4X+209, y=8Y+4X` gives `Y²+XY=X³−8125X−282568`. Cremona's table gives rank 0 and torsion order 4 for this exact minimal model, 195a5. The three roots 0, 1, 625 already give all nonidentity torsion on the original model. Hence every affine rational point has `y=0`, a contradiction. The deduction covers every center, both corner positions and both signs. Each reduced numerator of an absolute normalized corner offset in any full square therefore has a prime divisor at least 5. The separate case of an **edge** offset of `24/25` is open here. [Cremona, allcurves data, row 195 a 5](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999) · [LMFDB 195.a2](https://www.lmfdb.org/EllipticCurve/Q/195/a/2)

The Lean declaration `MagicSquareDescent195.cremona195` supplies the exact affine-point premise of `grid_corner_numerators`. Its square-class descent and explicit halving give a strict decrease in the 2-adic denominator exponent. The corner exclusion is therefore unconditional in the pinned kernel. PARI/GP 2.17 also returned rank bounds `[0,0]` and torsion invariants `[2,2]`. For the edge position, the separate sieve leaves four covers. [Descent proof](Descent195.md) · [Final audit](../evidence/logs/Descent195Halving.lean.log) · [Grid bridge](../lean/MagicSquareResearch/Corner195.lean) · [Edge sieve](WitnessEdgeSieve.md)
