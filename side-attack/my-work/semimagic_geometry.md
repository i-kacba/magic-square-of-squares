# Rational coordinates for semimagic roots

## Shuffle and inverse chart

Index the physical grid `X` by `−1, 0, 1` and define `Y[u,v] = X[i,j]` for `(u,v) = (i+j,i−j)` modulo 3. If `Y[u,v]² = α[u]+β[v]`, each physical row and column visits each potential once, so its sum is `S = Σα + Σβ`. The physical row and column equalities are four independent linear conditions on the nine squared entries. The additive arrays form a five-dimensional vector space contained in their common kernel, so this is an equivalence. The root variety is geometrically integral. Squaring gives a finite flat cover of the projective space of additive squares, and the eight ratios of cell forms to one base cell form are independent square classes by valuations along their distinct zero hyperplanes.

Write each row of `Y` as `(x_i,y_i,z_i)`, in column order `0,1,2`. Normalize by `x₀+y₀=1`. Put

```
p_i = x_i+y_i                 p_0 = 1
d   = y_i²−x_i²               h   = z_i²−x_i²
λ   = 2(z_0−y_0)              s_i = 2(z_i−y_i)/λ, s_0 = 1
```

The differences `d,h` are independent of `i`. The reconstruction is

```
x_i = (p_i−d/p_i)/2
y_i = (p_i+d/p_i)/2
z_i = (p_i+d/p_i+λ s_i)/2
```

The condition `z_i²−y_i²=z_0²−y_0²` for `i=1,2`, after division by `λ`, becomes

```
(s_i²−1)λ + 2(s_i/p_i−1)d = 2(1−p_i s_i).
```

Choose `p₁,p₂,s₁,s₂` freely and solve the two linear equations for `λ,d`. Inserting the solution enforces both constant column differences. The formulas for `p_i,s_i` give the inverse, establishing rationality over `Q`.

The chart covers every point with pairwise distinct squared entries. Distinctness gives `d,h,h−d≠0`, so the scale, the `p_i`, and `λ` are nonzero. Write `a_i=s_i²−1`, `b_i=s_i/p_i−1`, and `c_i=p_i s_i−1`. If `b_i=0`, the row equation forces `λ=−2` or `p_i²=1`. If `c_i=0`, it forces `λ=−2d` or `p_i²=1`. The first alternatives give `h=0` and the second give `x_i²=x_0²`. Thus `b_i c_i≠0`. If the two linear rows are proportional, their augmented rows are also proportional by consistency. Say `(a_2,b_2,c_2)=t(a_1,b_1,c_1)`. The identity `a_i=b_i+c_i+b_i c_i` forces `t=1`. Then `p_1²=p_2²`, contradicting distinctness.

## Diagonals and Gram determinant

The physical main diagonal lies in column zero of `Y`, and its deficit relative to `S` is `d+h`. The antidiagonal is row zero of `Y`, and its deficit is `x_1²+x_2²−2x_0²`. Thus the full magic conditions are

```
λ(2(1+d)+λ)+8d = 0
p_1²+p_2²−2 + d²(p_1⁻²+p_2⁻²−2) = 0.
```

One can solve the first for `d=−λ(λ+2)/(2λ+8)` on its indicated open. For a fibration, project to the conic `y_0²+z_0²=2x_0²` of projective middle additive rows. Normalize such a row in an affine chart and put `m=x_0²`. Set `t=x_1²`. The remaining six roots square to `t,t+d,t−d,2m−t,2m−t+d,2m−t−d`. The six distinct finite zeros give six independent square classes generically. The degree-64 cover of the `t`-line has seven branch points counting infinity, each with inertia two. Riemann–Hurwitz gives `2g−2=64(−2+7/2)=96`, hence `g=49`.

A smooth model of the magic surface has irregularity zero. The Koszul resolution gives `H¹(O)=0` for the projective complete intersection, and the ordinary double points are rational singularities. The canonical bundle of that model is the pullback of `O(3)`, so the surface is of general type. A birational product of smooth curves would have their sum of genera equal to zero and would be rational. [Auel–Singer, Lemma 1.1](https://arxiv.org/html/2609.09351v1#S1)

The inner products of consecutive physical rows are, with additive indices modulo 3,

```
g[i,i+1] = x[2i] y[2i+1] + y[2i−1] z[2i] + z[2i−2] x[2i−1].
```

Substitute the chart formulas for each term. The Gram matrix has diagonal `S`, so

```
S³−det(X)² = S(g[−1,0]²+g[0,1]²+g[1,−1]²) − 2g[−1,0]g[0,1]g[1,−1].
```

On a magic board `S=3m=3x_0²`. Over `Q` the gap is strictly positive by Hadamard, since equality would give `det(X)/x_0³=±3√3`. For a rescaled board, the inner products and gap scale in degrees two and six respectively.

## Group law on rows and its limits

For `d h (d−h)≠0` the projective row curve with `y²=x²+d`, `z²=x²+h` on its affine chart is isomorphic to `E: V²=U(U+d)(U+h)`. A birational formula in both directions is

```
U = x²+xy+xz+yz,     V = −(x+y)(y+z)(z+x)
L = (3U²+2(d+h)U+dh)/(2V)
(x,y,z) = (V/U−L, V/(U+d)−L, V/(U+h)−L).
```

Indeed `U=(x+y)(x+z)`, `U+d=(y+x)(y+z)`, `U+h=(z+x)(z+y)`, and `L=−x−y−z`. The tangent meets the cubic a third time at abscissa `L²−(d+h)−2U=x²`, giving `H(P)=x²=U([2]P)` for the point `P` of the row. When `h=−d`, scaling all roots by `1/√d` fixes the curve to `E: V²=U³−U`. Birationally the magic surface is the quotient of the hypersurface `H(P_1)+H(P_2)=2H(P_0)` in `E³` by simultaneous negation. The two choices of scale differ by that involution. Over `Q` the squareclass of `d` still varies, giving the usual congruent-number twists. The hypersurface couples the three elliptic factors.

On a three-column strip, translating, multiplying, or adding elliptic points across rows gives rational transformations that keep `d,h` fixed. The shear `P₁→P₁+n P₀` is birational on the strip. To preserve both magic equations generically it would need `H(P₁+nP₀)=H(P₁)`. The magic incidence projects dominantly onto `(P₀,P₁)` because `H` is surjective geometrically. Translations preserving `H` preserve its pole set `E[2]` and therefore belong to `E[2]`. For `n≠0`, the generic `nP₀` varies, so the shear fails.

There is a stronger restriction on independent row maps at fixed `d,h=−d`. Suppose nonconstant rational maps `φ_i:E→E` preserve the magic incidence generically. Holding the other two rows fixed and varying a row over its generic `H`-fiber forces `H∘φ_i=f_i∘H` for some rational `f_i`. The incidence is geometrically integral on its affine chart by the degree-64 calculation with the first row fixed, so all generic sheets are included. Then `f_1(u)+f_2(v)=2f_0((u+v)/2)` for independent `u,v`. Mixed differentiation forces affine `f_i` with the same slope. Degree comparison gives `deg φ_i=1`. Each `f_i` permutes the finite branch values `{−d,0,d}` of `H`, so its constant term is zero and its slope is `±1`. For maps over the reals the negative slope is impossible at positive squared entries. The resulting operations preserve every squared cell and the primitive height. This excludes uniform independent multiplications and translations as a descent. Special coincidences of individual orbits are outside the argument.

A fixed-potential strip of `n` columns has row function field obtained by adjoining `n` square roots of distinct linear forms of one variable. Its genus is `1+2^(n−2)(n−3)` by the same branch calculation. For `n≥4` this gives a curve of genus at least five, so the elliptic group operations do not extend as degree-greater-than-one self-maps with those offsets fixed.

## Larger additive grids

In squared variables the commuting updates are the linear identities `s_12=s_1+s_2−s`. In additional lattice directions the solution is a sum of independent single-direction potentials. A single rational root update would already require `x_1²+x_2²−x²` to be a square in the rational function field, whereas the rank-three quadratic is irreducible and has odd valuation along its zero divisor. The linear consistency does not give a rational completion rule for roots.

There is a conditional transform that works at arbitrary sizes. Write `x_ij²=A_i−B_j` and take `f(t)=(a t+b)/(c t+d₀)` with `Δ=a d₀−b c≠0`. Then

```
f(A_i)−f(B_j) = Δ x_ij² / ((c A_i+d₀)(c B_j+d₀)).
```

This rationally lifts precisely when the displayed multipliers at nonzero cells are rational squares and denominators are defined. For inversion at `L`, if an auxiliary row and column yield nonzero squares `A_i−L=r_i²`, `L−B_j=t_j²`, take `f(t)=1/(t−L)` and obtain `x'_ij=x_ij/(r_i t_j)`. On any of the two proper arithmetic progressions with middle `q` and step `w`, the midpoint defect after `f` is `−2Δ c w²/((cq+d₀)((cq+d₀)²−c²w²))`. It is nonzero for `c≠0`. On a positive window a rational lift forces no pole between extremes in either progression since denominators within each sequence have a common sign. Reordering cannot restore the midpoint. Affine `f` gives projective rescaling and sign changes.

## Controls

`python3 semimagic_controls.py` verifies the inverse chart, both diagonal defects, the Gram formula, and the row-group inverse. Integer sums and the seven-line chart are exact, including all 512 sign assignments. Two algebraic-field round trips and their shears use 80-digit decimal arithmetic. The exact seven-line control has common sum `21609`, diagonals `38307,21609`, determinant `248699`, and gap `10028447176928`. The exact free parameters `(p₁,p₂,s₁,s₂)=(2,6,5,3)` give primitive positive roots `(30,5,90 / 50,78,21 / 75,54,22)` up to signs, with common sum `9025`. An exact two-by-two example verifies the zero-pivot inversion.

Bremner's grid has line sum `541875`. Its two entries with irrational roots are `360721` and `222121`. The biquadratic grid has line sum `1275` and its nonintegral roots are `√17,5√17,7√17,√321`. A shear breaks one diagonal on both of these full magic controls. [Bremner fixture](../../lean/MagicSquareResearch/WitnessBremnerPencil.lean#L8)
