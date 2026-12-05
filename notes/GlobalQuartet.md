# Four Gaussian phases in a magic square

Let `e²` be the central entry, and let `A,B,A+B,A−B` be the four signed integer offsets. If every offset is coprime to `e`, a primitive grid needs **at least four distinct primes dividing `e`**. Every such prime splits in the Gaussian integers. The conjugate exponents of the four actual opposite-pair phases have rank four over the rationals. After normalizing each prime row to signs, the columns are independent even over the field of three elements. Without the four coprimality hypotheses, a primitive grid supported on at most three primes must have a center prime dividing exactly one of its four offsets. [Grid and factorization theorem](../lean/MagicSquareResearch/GlobalQuartetGrid.lean) · [Sign matrix](../lean/MagicSquareResearch/GlobalQuartetRank.lean)

## From both offset relations to a quartic

Put `a=A/e²`, `b=B/e²`, `c=a+b`, and `d=a−b`. If an opposite pair has roots `r₊,r₋` and normalized offset `a`, then `X=r₊r₋/e²` satisfies `X²+a²=1`. We can choose either sign for `X` and write `z_A=X+ia`. Write `Y,Z,W` for the real coordinates of the other three phases. A distinct grid has `ab(a−b)(a+b)≠0`. [Offset reduction](../lean/MagicSquareResearch/Offsets.lean) · [Pair norm](../lean/MagicSquareResearch/SupportTorus.lean)

Write `R+iS=(X+ia)(Y+ib)`. Multiplying on the unit circle gives

```text
R²+S² = 1
a²+2Rab+b² = 1−R².
```

If the edge-pair product has the same real part `R`, then `c²+2Rcd+d²=1−R²` as well. Subtracting and using both layout equations gives

```text
(1+2R)a² − 2Rab + (1−2R)b² = 0
q² = 5R²−1,   q = ((1+2R)a−Rb)/b.
```

When `S≠0`, set `k=(1+R)/S` and `w=(1+R)q/S²`. They satisfy `w²=k⁴−3k²+1`. The descent below forces `k=0`, contradicting the circle equation and `S≠0`. When `S=0`, the first pair gives `a=±b`. For opposite real parts, exchange the corner coordinates and negate the difference phase to reduce to the same calculation. Consequently

```text
|XY−ab| ≠ |ZW−(a+b)(a−b)|.
```

The transformation `z ↦ −conj(z)` preserves the signed imaginary coordinate. On the unit circle, conjugation is inversion. The absolute value removes the outside sign. Hence for all four independent signs `εⱼ=±1`, the product `∏ zⱼ^εⱼ` differs from both `+1` and `−1`. The argument works for rational unit-circle points. The theorem `official_implies_separated_products` produces the four points at the same center from an official witness. [Coordinate calculation](../lean/MagicSquareResearch/GlobalQuartet.lean) · [Multiplicative statement](../lean/MagicSquareResearch/GlobalQuartetBlocks.lean)

## Descent on the auxiliary curve

A quartic solution gives the point `(x,y)=(k²,kw)` on `E: y²=x(x²−3x+1)`. The Lean proof shows that every rational affine point on this curve has `x=0`. It uses the companion curve `E′: w²=z(z+1)(z+5)` and the maps

```text
I(z) = (z+6+5/z)/4
D(u) = (u²−1)² / (4u(u²−3u+1)).
```

A nonzero `x` on `E` is a positive square `s²`, since its square-free class divides 1. On `E′` take `z=2x−3+2y/s` and `w=2sz`. Then `I(z)=x`, and the square class of `z` is in `{1,5,−1,−5}`. Substitution by `5/z` preserves `I`, and substitution by `−(z+5)/(z+1)` inverts it. These choices give a representative `z=t²`. Now `u=(z+3+w/t)/2` gives a nonzero point `(u,tu)` of `E` with `D(u)=x` or `D(u)=1/x`. [Square-class lemma](../lean/MagicSquareResearch/Descent195Classes.lean) · [Descent formulas](../lean/MagicSquareResearch/GlobalQuartetDescent.lean)

The measure is `|v₂(x)|`. A nonzero `x=s²` cannot be a 2-adic unit. If the numerator and denominator of `s` were both odd, clearing denominators in `(y/s)²=s⁴−3s²+1` would give a square congruent to 3 modulo 4. For `v₂(u)>0` the doubling formula gives `v₂(D(u))=−2−v₂(u)`. For `v₂(u)<0`, apply the same formula to `1/u` and use `D(1/u)=D(u)`. Each inverse step lowers the measure by two. [Descent audit](../evidence/logs/GlobalQuartetDescent.log)

## From integer roots to the sign matrix

For integer roots `u,v` with `u²=e²+D` and `v²=e²−D`, put `w=(u+v)/2+i(u−v)/2`. The roots have equal parity. Thus `w∈ℤ[i]`, `N(w)=e²`, and `Im(w²)=D`. The phase `U=w/conj(w)=(w/e)²` has imaginary part `D/e²` and rational real part `uv/e²`. [Integer pair and normalization](../lean/MagicSquareResearch/GlobalQuartetFactors.lean)

In a primitive nine-cell grid every prime `p|e` is `1 mod 4`. Fix one Gaussian factor `πₚ` of norm `p` for all four pairs, and write `pᵏ∥e`. If `gcd(|D|,e)=1`, then the rational integer `p` cannot divide `w` in `ℤ[i]`, since it would divide `Im(w²)=D`. Splitting off the factors of `w` above `p` gives `πₚ^j conj(πₚ)^(2k−j)`. An intermediate exponent would give `πₚ conj(πₚ)=p` as a divisor. Thus the whole exponent lies on one side. The remaining Gaussian unit has phase `±1`. The factorization theorem constructs signs for which the **actual** `U` equals, up to a real sign, the product of `((πₚ/conj(πₚ))^(2k))^sₚ` over the center primes. The matrix entry in Lean is `multiplicity πₚ w − multiplicity πₚ (conj w)`, the exponent in the quotient. The kernel identifies it with `2k sₚ`, where `sₚ∈{−1,1}`. At the selected factor the multiplicity is exactly `2k`, since a larger power would exceed the available norm exponent. At its conjugate the multiplicity is zero. [Primitive factorization](../lean/MagicSquareResearch/GlobalQuartetFactors.lean) · [Gaussian multiplicities](../lean/MagicSquareResearch/GlobalQuartetValuations.lean) · [Pair-phase factorization](../lean/MagicSquareResearch/GlobalQuartetGrid.lean) · [Split-prime theorem](../lean/MagicSquareResearch/ResidueBranches.lean)

For three blocks the four types, after reversing whole columns as needed, are `PQT, PQ/T, PT/Q, P/(QT)`. The first times the fourth equals the second times the third. Repeating a type repeats an absolute offset. The formal theorem covers every permutation, unit sign, and inversion. The corresponding rational rank argument for any number of blocks takes a basis of at most three rows and switches signs to make its first row positive. Four distinct columns then require three basis rows and all four combinations of signs in the remaining two. The rectangle relation annihilates the basis and therefore every row. [Three-block exclusion](../lean/MagicSquareResearch/GlobalQuartetBlocks.lean)

The kernel proof gives a stronger rank statement directly. Consider a putative dependence among the four sign columns over `𝔽₃`. Each nonzero coefficient is a sign. With one nonzero coefficient no sign row can annihilate it. With two, the indicated columns agree up to sign. With three, each annihilating row has three identical signed terms, again forcing two columns to agree up to sign. In both cases the corresponding products agree up to inversion, contradicting distinct absolute offsets. With all four coefficients nonzero, a sum of four integer signs is even and belongs to `[−4,4]`. If divisible by three it is zero, giving the forbidden four-factor character. Lean checks the finite sign cases. An integral dependence on the rational columns would have every coefficient divisible by three and would descend under division by three. Finally, multiplying each prime row by its nonzero `2k` preserves rational rank. The `𝔽₃` result applies to the **normalized** rows, since `3` can divide `k`. [Modular and rational rank](../lean/MagicSquareResearch/GlobalQuartetRank.lean) · [Weighted matrix at an actual grid](../lean/MagicSquareResearch/GlobalQuartetGrid.lean)

Primitivity excludes a common prime divisor of all nine entries. It still allows a center prime to divide an offset. In that case the prime divides at most one direction, and the proof permits an interior exponent there. In particular at support size at most three there must be a center prime with exactly one such direction. Different primes may have different exceptional directions. The existing minimal-center equivalence gives a primitive representative for any official witness, so this alternative applies at that representative's own center. At support size four or larger, the full-rank all-coprime branch also remains. The auxiliary descent starts after a multiplicative relation has been established. [Minimal primitive representative](../lean/MagicSquareResearch/Primitive.lean) · [Primitive small-support exception](../lean/MagicSquareResearch/GlobalQuartetGrid.lean) · [Uniqueness for one prime](../lean/MagicSquareResearch/WitnessDescent.lean)

## Relation to previous work

MagicNumbers uses exactly `Z=w/e`, `U=Z²`. Its computer-assisted theorem excludes `(U_a U_b)^4=±(U_c U_d)^3` for every partition and every independent conjugation, also for common nonzero multiples of these exponents. Both arguments eliminate a pair of unit-circle conics. The primitive exponent magnitudes are `(4,4,3,3)` there and `(1,1,1,1)` here. [MagicNumbers, 3:4 paired-phase theorem and normalization](https://labs.ofertiber.com/magic-square/research.html?doc=research%2Fthree-prime-20260909%2Fpaired-phase%2FTHEOREM.md)

Schwarz already excludes **all** three-prime configurations whose local indices are balanced or extreme, including arbitrary exponents. His §1 also supplies an antecedent for the equal-exponent obstruction on a full grid. Absorb signs and conjugations to put the relation in the form `AD=BC`. Choose unit-circle square roots `P²=AD, Q²=A/C, T²=A/B` with `PQT=A`. Then the four phases are `PQT, PQ/T, PT/Q, P/(QT)`, in a suitable order. An axis factor would repeat an absolute projection. The three tangents are rational even when the chosen square roots have irrational coordinates, because `tan(arg P)=Im(P²)/(1+Re(P²))`, and likewise for `Q,T`. Schwarz's projection formulas (4), two equation-space orbits (6), and descent (7)–(8) now apply without a prime-support hypothesis. His auxiliary curve is precisely `E′` above. The direct real-part reduction and the Lean certificates here give a separate proof and a rank formulation. The arithmetic three-prime exclusion was already available. [Schwarz, §1 and balanced/extreme classification](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/220c912a01186b406128abb6b6e74fc4d9cc4f2f/research/prime-support/three-block-squarefree.md)

## Factored controls

* At `e=1885=5·13·29`, use the fourth powers of `(2+i)(3±2i)(5±2i)` with successive choices `++, −−, +−, −+`. Division by `e²` gives four norm-one phases. The signed integer offsets are `−1871016, −3201576, 1567944, 3036264`. Each gives a genuine opposite square pair. Their absolute offsets are distinct, the rectangle product equality holds, and both prescribed additive equations fail. [Three-block control](../lean/MagicSquareResearch/GlobalQuartetControls.lean)
* At `e=69745=5·13·29·37`, add `6+i` and use `++++, +−+−, ++−−, +−−+`. The four coprime square pairs have distinct absolute offsets. The sets of absolute real parts of `z_A z_B^(±1)` and `z_C z_D^(±1)` are disjoint. Thus a common center and entirely extreme factors alone do not force the forbidden character. Both additive equations fail. The displayed matrix has determinant of magnitude 16. [Four-block control](../lean/MagicSquareResearch/GlobalQuartetControls.lean) · [Determinant certificate](../lean/MagicSquareResearch/GlobalQuartetExtremal.lean)
* The same four Gaussian factors also realize the signs `++++, +−++, ++−+, +++−` at the same center. Here the determinant has magnitude 8. Lean checks the exact pairs, coprimality, distinctness and the failure of both prescribed equations. Thus genuine extreme square pairs of full rank admit both determinant magnitudes. For both fixtures Lean also verifies that no sum of two absolute offsets equals a third. This excludes every permutation and choice of signs for a grid layout. [Second determinant certificate](../lean/MagicSquareResearch/GlobalQuartetExtremal.lean)

The workshop uses Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The kernel audit permits `propext`, `Classical.choice`, and `Quot.sound`. [Phases](../evidence/logs/GlobalQuartet.log) · [Blocks](../evidence/logs/GlobalQuartetBlocks.log) · [Rank](../evidence/logs/GlobalQuartetRank.log) · [Factors](../evidence/logs/GlobalQuartetFactors.log) · [Multiplicities](../evidence/logs/GlobalQuartetValuations.log) · [Grid](../evidence/logs/GlobalQuartetGrid.log) · [Controls](../evidence/logs/GlobalQuartetControls.log) · [Determinants](../evidence/logs/GlobalQuartetExtremal.log)
