# Four rectangle maps and effective height at a fixed slope

1 December 2026. **A certified bound `rank J(ℚ) ≤ 3` gives a computable bound on `x=e²/g`, hence on the primitive center root `e`, for any fixed admissible `A,B`.** The calculation requires the rank upper bound and explicit curve arithmetic. It uses no basis or regulator of `J(ℚ)`. Rank zero is excluded by 22 rational points forced by any full lift.

## The common square class and the four maps

Write the two positive corner offsets as `gA,gB`, with coprime integers `0<A<B`, `B≠2A`, and `g>0`. The nine signed shifts are `K={iA+jB: i,j∈{−1,0,1}}`. In this range the only additional coincidence is at `B=2A`. Positivity requires `x=e²/g>A+B`. With `r_k` the positive root of `e²+gk`, the rational quantities `q_k=r_k/e` satisfy

```text
q_0 = 1,   q_k² = (x+k)/x.
```

This is the full fixed-slope covering curve `C` after normalization and smooth projective completion. It allows any common square class of `x+k`, by dividing by the central value `x`. Requiring the individual `x+k` to be squares would restrict the model. The eight radicands for `k≠0` are independent modulo squares over `ℚ̄(x)`, since at `−k` only its own radicand has odd valuation. Thus `C→P¹_x` has degree 256. At each of the nine points `−k` the inertia has order two. At zero this inertia negates all eight radicals, and at infinity the radicands have even valuation. Riemann–Hurwitz gives genus 321.

For `s=0,−A,−B,−A−B`, put `R_s={s,s+A,s+B,s+A+B}`. Each contains zero. The morphism `f_s` to `J` is

```text
X_s = x+s,   Y_s = x² ∏_{k∈R_s} q_k,
J: Y² = X(X+A)(X+B)(X+A+B).
```

Take the branch point `(0,0)` as identity. With `D=AB(A+B)`, the coordinates `U=AB+D/X`, `V=DY/X²` give `V²=U(U+A²)(U+B²)`. In these coordinates the involution `Y↦−Y` is negation. Each rectangle has a radical unique to it, at shifts `A+B,B−A,A−B,−A−B`, respectively. Its sign flip negates that map alone. If a sum of the four maps with endomorphism coefficients were constant, subtracting its transform under a single such flip would make twice that coefficient times the corresponding map constant. A nonzero endomorphism is an isogeny, so every coefficient vanishes. This proves independence even over `End(J_{ℚ̄})`, modulo constant maps.

The four-map image has function field generated over `ℚ(x)` by its four rectangle products. The four sign characters are independent, so the normalized image `C_R` has degree 16 over the `x`-line. All nine branch points survive. At zero all four rectangles have an odd number of noncentral radicals, and every nonzero shift belongs to at least one rectangle. Riemann–Hurwitz now gives genus 21. It suffices to do height computations on `C_R`.

## Effective Dem’janenko–Manin bound

On `C_R` each `f_s` has degree 8 and `U∘f_s` has degree 16. For distinct `s,t`, put `G_±=f_s±f_t`. Their degrees agree because one sign flip exchanges them. The theorem of the square for the divisor of the identity on `J` gives `deg G_++deg G_−=2deg f_s+2deg f_t=32`. Equivalently, on `J×J` the divisor of `U(P)−U(Q)` has zero divisors the diagonal and anti-diagonal and pole divisors twice each identity axis. Thus each `G_±` has degree 16, and `U∘G_±` has degree 32. This fixes the leading height coefficients. [Viada, §1 and Theorem 1.3](https://arxiv.org/pdf/1609.04615)

Use absolute logarithmic heights and the convention `ĥ(P)=½h(U(P))+O(1)`. Let `B₀≥0` be a computable constant with `ĥ(f_s(P))≥h(x(P))/2−B₀` for all four maps. Each `U∘f_s` is a fractional linear change of `x`. Its two height comparison constants follow from the matrix and its inverse. The canonical height comparison constant is computable by telescoping the degree-four duplication map in `U` with a coefficient and resultant bound. [Silverman, *The difference between the Weil height and the canonical height*, Math. Comp. 55 (1990), pp. 723–743](https://doi.org/10.1090/S0025-5718-1990-1035944-5)

For the sum and difference maps the following Riemann–Roch computation supplies a concrete upper bound. Let `D₀=x*∞` denote the pullback divisor of infinity under `x` and `E_z=z*∞` the pullback under `z=U∘G_±`. The line bundle `L=21D₀−9E_z` has degree `21·16−9·32=48≥2·21`, so its complete linear system is basepoint free. Compute a basis `(s_l)` over `ℚ`. Tensor these sections with the degree-nine monomials in the two sections defining `z`. They define the Segre map with height `9h(z)+h([s_l])` and are sections of `21D₀`.

Here is an effective comparison with `21h(x)`. In each of the two affine charts of the `x`-line, divide the tensor sections by the corresponding nonvanishing `21`st-power coordinate section. The ratios are regular on the inverse images of those charts and integral over `ℚ[x]` or `ℚ[1/x]`, since the map to the line is finite. Compute monic equations for the ratios. At any place choose the chart with parameter of absolute value at most one. Polynomial coefficient bounds and the monic root bound control the ratios there. The sum of the logarithms of these local constants is finite and computable, with only coefficient denominators contributing at finite primes. Since `h([s_l])≥0`, this gives `9h(z)≤21h(x)+K_z`. Taking all twelve maps and applying the duplication height comparison gives a computable `C₀≥0` with `ĥ(f_s(P)±f_t(P))≤7h(x(P))/6+C₀`.

Set `K₀=(C₀+2B₀)/2`. Polarization, using both the sum and difference bounds, gives `|⟨f_s(P),f_t(P)⟩|≤h(x(P))/12+K₀`. For `h(x)>4(B₀+3K₀)` the four-by-four Gram matrix has positive diagonal and is strictly diagonally dominant, hence positive definite. The four rational points would then be independent modulo torsion. Therefore a certified rank at most three implies

```text
h(x) ≤ 4(B₀+3K₀),   e ≤ exp(2(B₀+3K₀)).
```

This is a finite decision for the fixed slope by exact square tests on the bounded rational `x`. The necessary Mordell–Weil input is a certified rank upper bound, for example a sufficient descent bound. Generators, regulator, saturation and numerical point-height estimates are unnecessary. If the rank is unknown, the height conclusion remains conditional. Viada’s explicit theorem is an independent option using the transverse image in `J⁴`, of genus 21 and Segre degree `4·3·8=96`. An integral relation between the four rational points modulo torsion gives point rank at most three in her sense after multiplying the relation to kill torsion. This use avoids any assumption that `J(ℚ)` is stable under geometric CM endomorphisms. [Viada, Theorem 1.3 and §6.1](https://arxiv.org/pdf/1609.04615)

## Scale recovery, rank zero, and uniformity

Primitivity gives `gcd(e,g)=1`: a prime dividing both would divide every entry and therefore every root. In lowest terms `x=n/d>0` one has exactly `n=e²,d=g`. Conversely, from a rational full lift choose the positive roots `q_k`, and let `e` be the least common multiple of their denominators. The integer root vector is primitive: a common factor could be divided out of every scaled root, including the center, giving a smaller common denominator. Each denominator squared divides `n`, so `e²|n`. The integer corner differences imply `e²A/x,e²B/x∈ℤ`, and `gcd(A,B)=1` implies `g=e²/x∈ℤ`. Thus `n|e²` and equality follows. Here `x>1`, so `h(x)=2 log e`.

A full lift gives four distinct positive `X_s`. Reflection `X↦−A−B−X` preserves the quartic and gives four more distinct abscissae below `−A−B`. Their ordinates are nonzero. Taking both signs yields 16 points, and the four branch points and two rational infinities give a total of 22. In the infinity chart `u=1/X,v=Y/X²` the two points have `u=0,v=±1`. Mazur’s torsion classification bounds the order of rational torsion by 16, so rank zero is impossible. [Mazur, *Modular curves and the Eisenstein ideal*, Introduction, Theorem (8), and Chapter III, Theorem (5.1)](https://doi.org/10.1007/BF02684339)

There is a slope-relative uniform version of the height construction. Use the scaled base coordinate `x/A` and parameter `t=B/A` over `ℚ(t)`. The degrees and genus above are constant on the admissible locus. Compute the Riemann–Roch bases and monic equations there, then spread them out away from a finite computable exceptional set. Clear denominators in the identities. The locus of common zeros of the sections has proper image in the parameter line since the curve family is projective and the generic sections are basepoint free. It can be excluded by elimination. All remaining constants in the monic root bounds, the Möbius comparisons and duplication are heights of fixed rational functions evaluated at `t`, bounded by computable multiples of `1+h(t)`. The finitely many admissible excluded slopes can use the fixed-slope construction separately. Hence there are computable slope-independent `c₁,c₂` with `h(x)≤c₁h(t)+c₂` whenever the rank bound holds, using `h(x)≤h(x/A)+log A`. This does not bound the slope height.

The rank bound itself does not hold for all slopes. Dujella’s record table lists Singh’s 2026 rank-ten curve with rational torsion `ℤ/2×ℤ/4`. Its largest rational cubic root is `387480259524520325140`. Subtracting the other two roots from it gives respectively `5418397845²` and `33661279586²`. Translating that root to zero gives the present Weierstrass model with those coprime `A,B`, and `B≠2A`. This is a counterexample to a universal rank-at-most-three premise. The rank-ten claim belongs to the source. A rank lower bound of four for these parameters follows independently from the following elementary certificate. [Dujella’s table, Singh (2026)](https://web.math.pmf.unizg.hr/~duje/tors/z2z4.html)

Use record points 1, 2, 3, 4, 6, 7 after shifting the largest root to zero. Their new x-coordinates are all negative. For the standard first Kummer coordinate `[U]`, the sign and the valuation parities at `2,3,5,7,11` give the following rows over `F₂`, with columns in that point order.

```text
sign  1 1 1 1 1 1
   2  0 1 1 1 0 1
   3  1 1 1 1 0 0
   5  1 0 0 1 0 1
   7  1 1 0 1 1 1
  11  0 0 1 0 0 1
```

The matrix has rank six. The map given by `[U]` is the Kummer coordinate for the root at zero, and factors through `J(ℚ)/2J(ℚ)`. Hence that quotient has dimension at least six. The curve has full rational 2-torsion, which contributes dimension two, so the rank is at least four. The point coordinates, valuations and binary kernel are checked in Lean. No rank software or assumption on the reported rank ten is needed for this counterexample. [Cassels, *Second descents for elliptic curves*](https://doi.org/10.1515/crll.1998.001)

[RectangleHeight.lean](../lean/MagicSquareResearch/RectangleHeight.lean) checks the square-class product, reflection, abscissa inequalities, Weierstrass substitution, primitive scale coprimality, record-curve conversion, and the six-point certificate. Independence, the degree and height argument, uniformity and Mazur’s theorem are used in prose. The audit lists only `propext`, `Classical.choice` and `Quot.sound`. [Pinned-kernel audit](../evidence/logs/RectangleHeight.log)
