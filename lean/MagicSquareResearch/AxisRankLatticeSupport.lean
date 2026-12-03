import MagicSquareResearch.AxisRankLatticeTriangle

/-! Bounds on the signed coefficient products of a short planar lattice triple. -/

namespace MagicSquareAxisRankLattice.Support

/-- Sum of the squared relation coefficients. -/
noncomputable def coefficientSquares (a b c : ℤ) : ℝ :=
  (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2

/-- Product of the four coefficient sums, taking sign patterns up to overall sign. -/
noncomputable def signedSumsProduct (a b c : ℤ) : ℝ :=
  ((a : ℝ)+b+c) * (-(a : ℝ)+b+c) * ((a : ℝ)-b+c) * ((a : ℝ)+b-c)

private theorem coefficients_nonneg (a b c : ℤ) : 0 ≤ coefficientSquares a b c := by
  unfold coefficientSquares
  positivity

private theorem minors_trace {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    (u v w : ℤ × ℤ) :
    3*L^2 * coefficientSquares (det v w) (det w u) (det u v) ≤
      (sqNorm A B C u + sqNorm A B C v + sqNorm A B C w)^2 := by
  let X : ℝ := (u.1 : ℝ)^2 + (v.1 : ℝ)^2 + (w.1 : ℝ)^2
  let Y : ℝ := (u.2 : ℝ)^2 + (v.2 : ℝ)^2 + (w.2 : ℝ)^2
  let Z : ℝ := (u.1 : ℝ)*u.2 + (v.1 : ℝ)*v.2 + (w.1 : ℝ)*w.2
  let D := A*C-(B/2)^2
  let T := sqNorm A B C u + sqNorm A B C v + sqNorm A B C w
  let S := coefficientSquares (det v w) (det w u) (det u v)
  have hA : 0 < A := hL.trans_le (by
    simpa [latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula] using
      minimum (1,0) (by decide))
  have hermite : 3/4*L^2 ≤ D := Triangle.hermite_sq hL minimum
  have hD : 0 ≤ D := by nlinarith only [hermite, sq_nonneg L]
  have det_outer : X*Y-Z^2 = S := by
    simp only [X, Y, Z, S, coefficientSquares, det]
    push_cast
    ring
  have trace : T = A*X + B*Z + C*Y := by
    simp only [T, X, Y, Z, latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula]
    ring
  have discriminant :
      A^2*(T^2-4*D*(X*Y-Z^2)) =
        (A^2*X + A*B*Z + (B^2/4-D)*Y)^2 + 4*D*(A*Z+(B/2)*Y)^2 := by
    rw [trace]
    dsimp [D]
    ring
  have traceSq : 4*D*S ≤ T^2 := by
    rw [det_outer] at discriminant
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos hA) (sub_neg.mpr h)
    rw [discriminant] at hneg
    exact (not_lt_of_ge (by positivity)) hneg
  have lower := mul_le_mul_of_nonneg_right hermite (coefficients_nonneg (det v w) (det w u) (det u v))
  change 3/4*L^2*S ≤ D*S at lower
  change 3*L^2*S ≤ T^2
  linarith only [lower, traceSq]

private theorem divided_minors_trace {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : ℤ × ℤ} {g a b c : ℤ} (hg : g ≠ 0)
    (ha : det v w = g*a) (hb : det w u = g*b) (hc : det u v = g*c) :
    3*L^2 * coefficientSquares a b c ≤
      (sqNorm A B C u + sqNorm A B C v + sqNorm A B C w)^2 := by
  have hgSq : 1 ≤ (g : ℝ)^2 := by
    simpa using
      (latticeLemma% AxisRankLatticeTriangle Triangle.sq_le_of_dvd) (one_dvd g) hg
  have hscale : coefficientSquares a b c ≤ coefficientSquares (det v w) (det w u) (det u v) := by
    rw [ha, hb, hc, show coefficientSquares (g*a) (g*b) (g*c) =
        (g : ℝ)^2 * coefficientSquares a b c by simp only [coefficientSquares, Int.cast_mul]; ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgSq (coefficients_nonneg a b c)
  exact (mul_le_mul_of_nonneg_left hscale (by positivity)).trans (minors_trace hL minimum u v w)

/-- The weak bound applies to the signed minors and to their primitive reduction. -/
theorem primitive_minors_sq_le {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u ≤ ρ*L) (hv : sqNorm A B C v ≤ ρ*L)
    (hw : sqNorm A B C w ≤ ρ*L) {g a b c : ℤ} (hg : g ≠ 0)
    (ha : det v w = g*a) (hb : det w u = g*b) (hc : det u v = g*c) :
    coefficientSquares a b c ≤ 3*ρ^2 := by
  have nonneg := (latticeLemma% AxisRankLatticeTriangle Triangle.sqNorm_nonneg) hL minimum
  have traceNonneg : 0 ≤ sqNorm A B C u + sqNorm A B C v + sqNorm A B C w := by
    linarith only [nonneg u, nonneg v, nonneg w]
  have traceLe : sqNorm A B C u + sqNorm A B C v + sqNorm A B C w ≤ 3*(ρ*L) := by
    linarith only [hu, hv, hw]
  have traceSq := pow_le_pow_left₀ traceNonneg traceLe 2
  have lower := divided_minors_trace hL minimum hg ha hb hc
  have scaled : (3*L^2) * coefficientSquares a b c ≤ (3*L^2) * (3*ρ^2) := by
    nlinarith only [lower, traceSq]
  exact le_of_mul_le_mul_left scaled (by positivity)

/-- Strict upper bounds on all three squared lengths give a strict bound on the
sum of squared signed minors, also after division by their common gcd. -/
theorem primitive_minors_sq_lt {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L) {g a b c : ℤ} (hg : g ≠ 0)
    (ha : det v w = g*a) (hb : det w u = g*b) (hc : det u v = g*c) :
    coefficientSquares a b c < 3*ρ^2 := by
  let T := sqNorm A B C u + sqNorm A B C v + sqNorm A B C w
  have nonneg := (latticeLemma% AxisRankLatticeTriangle Triangle.sqNorm_nonneg) hL minimum
  have traceNonneg : 0 ≤ T := by linarith only [nonneg u, nonneg v, nonneg w]
  have traceLt : T < 3*(ρ*L) := by linarith only [hu, hv, hw]
  have traceSq : T^2 < (3*(ρ*L))^2 := by
    nlinarith only [mul_pos (sub_pos.mpr traceLt)
      (show 0 < 3*(ρ*L) + T by linarith only [traceLt, traceNonneg])]
  have lower := divided_minors_trace hL minimum hg ha hb hc
  change 3*L^2 * coefficientSquares a b c ≤ T^2 at lower
  have scaled : (3*L^2) * coefficientSquares a b c < (3*L^2) * (3*ρ^2) := by
    nlinarith only [lower, traceSq]
  by_contra! h
  exact (not_le_of_gt scaled) (mul_le_mul_of_nonneg_left h (by positivity))

/-- The four signed sums have absolute product at most the squared quadratic sum. -/
theorem signed_sums_product_le (a b c : ℤ) :
    |signedSumsProduct a b c| ≤ (coefficientSquares a b c)^2 := by
  have h :
      signedSumsProduct a b c = (coefficientSquares a b c)^2 -
        2*((a : ℝ)^4 + (b : ℝ)^4 + (c : ℝ)^4) := by
    unfold signedSumsProduct coefficientSquares
    ring
  rw [abs_le, h]
  constructor
  · have hs : (a : ℝ)^4 + (b : ℝ)^4 + (c : ℝ)^4 ≤ (coefficientSquares a b c)^2 := by
      unfold coefficientSquares
      nlinarith only [sq_nonneg ((a : ℝ)*(b : ℝ)), sq_nonneg ((a : ℝ)*(c : ℝ)),
        sq_nonneg ((b : ℝ)*(c : ℝ))]
    linarith only [hs]
  · have hs : 0 ≤ (a : ℝ)^4 + (b : ℝ)^4 + (c : ℝ)^4 := by positivity
    linarith only [hs]

/-- The strict signed-product bound for a short lattice triple. -/
theorem signed_sums_product_lt {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L) {g a b c : ℤ} (hg : g ≠ 0)
    (ha : det v w = g*a) (hb : det w u = g*b) (hc : det u v = g*c) :
    |signedSumsProduct a b c| < 9*ρ^4 := by
  have short := primitive_minors_sq_lt hL minimum hu hv hw hg ha hb hc
  have hSq : (coefficientSquares a b c)^2 < (3*ρ^2)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr short)
      (show 0 < 3*ρ^2 + coefficientSquares a b c by
        linarith only [short, coefficients_nonneg a b c])]
  exact (signed_sums_product_le a b c).trans_lt (by nlinarith only [hSq])

private theorem ordered_difference_product {x y : ℝ} (h : |y| ≤ |x|) :
    |x*y*(x^2-y^2)| ≤ 2/(3*Real.sqrt 3) * |x|^4 := by
  have sq : y^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) h 2
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr sq), ← sq_abs x, ← sq_abs y]
  let r := Real.sqrt 3
  have rpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have rSq : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have factor :
      2 * |x|^4 - 3*r*(|x| * |y| * (|x|^2 - |y|^2)) =
        |x| * (r * |y| - |x|)^2 * (r * |y| + 2 * |x|) := by
    linear_combination -(|x| * r * |y|^3)*rSq
  have fac_nonneg : 0 ≤ |x| * (r * |y| - |x|)^2 * (r * |y| + 2 * |x|) := by positivity
  calc
    _ ≤ (2*|x|^4)/(3*r) := by
      apply (le_div_iff₀ (show 0 < 3*r by positivity)).mpr
      nlinarith only [factor, fac_nonneg]
    _ = _ := by ring

/-- The sharp homogeneous bound for the product from a zero-sum affine row. -/
theorem difference_product_le (x y : ℝ) :
    |x*y*(x^2-y^2)| ≤ 2/(3*Real.sqrt 3) * (max |x| |y|)^4 := by
  rcases le_total |y| |x| with h | h
  · rw [max_eq_left h]
    exact ordered_difference_product h
  · rw [max_eq_right h, show x*y*(x^2-y^2) = -(y*x*(y^2-x^2)) by ring, abs_neg]
    exact ordered_difference_product h

private theorem displacement_coefficient_sq_lt {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v z : ℤ × ℤ} {i : ℤ} (hz : z ≠ 0)
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hi : u-v = i • z) : (i : ℝ)^2 < 4*ρ := by
  let Q := sqNorm A B C
  have energy : Q (u-v) + Q (u+v) = 2*(Q u + Q v) := by
    simp only [Q, latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have nonneg := (latticeLemma% AxisRankLatticeTriangle Triangle.sqNorm_nonneg) hL minimum
  have bound : Q (u-v) < 4*(ρ*L) := by linarith only [energy, hu, hv, nonneg (u+v)]
  change sqNorm A B C (u-v) < 4*(ρ*L) at bound
  rw [hi, latticeLemma% AxisRankLatticeThreeBounds sqNorm_smul] at bound
  have lower := mul_le_mul_of_nonneg_left (minimum z hz) (sq_nonneg (i : ℝ))
  by_contra! h
  nlinarith only [bound, lower, mul_le_mul_of_nonneg_right h hL.le]

/-- A zero-sum primitive row on three points that are not all identical.
The product of its coefficients times the endpoint coefficient difference
has a quadratic bound in the length parameter. -/
theorem zero_sum_primitive_abs_product_lt {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L) (hne : u ≠ v ∨ w ≠ v)
    {a b c : ℤ} (primitive : IsCoprime a c) (hsum : a+b+c = 0)
    (relation : a • u + b • v + c • w = 0) :
    |(a : ℝ)*(b : ℝ)*(c : ℝ)*((c : ℝ)-(a : ℝ))| <
      32/(3*Real.sqrt 3) * ρ^2 := by
  obtain ⟨r,s,bezout⟩ := primitive
  let x := u-v
  let y := w-v
  have hrel : a • x + c • y = 0 := by
    calc
      _ = (a • u + b • v + c • w) - (a+b+c) • v := by
        dsimp only [x,y]
        module
      _ = 0 := by rw [relation, hsum, zero_smul, sub_zero]
  have hline : det x y = 0 := by
    by_contra h
    have hc : c = 0 := by
      have hdet := congrArg (det x) hrel
      have det_zero : det x 0 = 0 := by simp [det]
      rw [latticeLemma% AxisRankLatticeThreeBounds det_add_right,
        latticeLemma% AxisRankLatticeThreeBounds det_smul_right,
        latticeLemma% AxisRankLatticeThreeBounds det_smul_right,
        latticeLemma% AxisRankLatticeThreeBounds det_self, mul_zero, zero_add, det_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_right h
    have hx : x ≠ 0 := by
      intro hx
      exact h (by simp [hx, det])
    have ha : a = 0 := by
      have ax : a • x = 0 := by simpa [hc] using hrel
      exact (smul_eq_zero.mp ax).resolve_right hx
    simp [ha, hc] at bezout
  have direction : ∃ (z : ℤ × ℤ) (i j : ℤ), z ≠ 0 ∧ x = i • z ∧ y = j • z := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact hne.elim (fun h => h (sub_eq_zero.mp hx)) (fun h => h (sub_eq_zero.mp hy))
      exact ⟨y, 0, 1, hy, by simpa using hx, by simp⟩
    · exact (latticeLemma% AxisRankLatticeTriangle Triangle.common_direction) hx hline
  obtain ⟨z,i,j,hz,hi,hj⟩ := direction
  have hscalar : a*i+c*j = 0 := by
    have scale : (a*i+c*j) • z = 0 := by
      rw [add_smul, ← smul_smul, ← smul_smul, ← hi, ← hj, hrel]
    exact (smul_eq_zero.mp scale).resolve_right hz
  let k := r*j-s*i
  have hjk : j = k*a := by
    dsimp [k]
    linear_combination -j*bezout + s*hscalar
  have hik : -i = k*c := by
    dsimp [k]
    linear_combination i*bezout - r*hscalar
  have hk : k ≠ 0 := by
    intro hk
    have hi0 : i = 0 := by simpa [hk] using hik
    have hj0 : j = 0 := by simpa [hk] using hjk
    have huv : u = v := sub_eq_zero.mp (by simpa [hi0] using hi)
    have hwv : w = v := sub_eq_zero.mp (by simpa [hj0] using hj)
    exact hne.elim (fun h => h huv) (fun h => h hwv)
  have hjR : (j : ℝ) = (k : ℝ)*a := by exact_mod_cast hjk
  have hiR : (i : ℝ) = -(k : ℝ)*c := by
    exact_mod_cast (show i = -k*c by linear_combination -hik)
  have hbR : (b : ℝ) = -(a : ℝ)-c := by exact_mod_cast (show b = -a-c by omega)
  have scale :
      (i : ℝ)*(j : ℝ)*((i : ℝ)^2-(j : ℝ)^2) =
        (k : ℝ)^4*((a : ℝ)*(b : ℝ)*(c : ℝ)*((c : ℝ)-(a : ℝ))) := by
    rw [hiR, hjR, hbR]
    ring
  have hk2 : 1 ≤ (k : ℝ)^2 := by
    simpa using
      (latticeLemma% AxisRankLatticeTriangle Triangle.sq_le_of_dvd) (one_dvd k) hk
  have hk4 : 1 ≤ (k : ℝ)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk2) (show 0 ≤ (k : ℝ)^2+1 by positivity)]
  have scaleLe :
      |(a : ℝ)*(b : ℝ)*(c : ℝ)*((c : ℝ)-(a : ℝ))| ≤
        |(i : ℝ)*(j : ℝ)*((i : ℝ)^2-(j : ℝ)^2)| := by
    conv_rhs => rw [scale, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ)^4 by positivity)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk4
      (abs_nonneg ((a : ℝ)*(b : ℝ)*(c : ℝ)*((c : ℝ)-(a : ℝ))))
  have ib := displacement_coefficient_sq_lt hL minimum hz hu hv hi
  have jb := displacement_coefficient_sq_lt hL minimum hz hw hv hj
  let R := max |(i : ℝ)| |(j : ℝ)|
  have R2 : R^2 < 4*ρ := by
    rcases le_total |(i : ℝ)| |(j : ℝ)| with h | h
    · simpa only [R, max_eq_right h, sq_abs] using jb
    · simpa only [R, max_eq_left h, sq_abs] using ib
  have R4 : R^4 < 16*ρ^2 := by
    nlinarith only [mul_pos (sub_pos.mpr R2)
      (show 0 < 4*ρ + R^2 by linarith only [R2, sq_nonneg R])]
  have constant : 0 < 2/(3*Real.sqrt 3) := by positivity
  calc
    _ ≤ _ := scaleLe
    _ ≤ 2/(3*Real.sqrt 3) * R^4 := difference_product_le (i : ℝ) (j : ℝ)
    _ < 2/(3*Real.sqrt 3) * (16*ρ^2) := mul_lt_mul_of_pos_left R4 constant
    _ = _ := by ring

#print axioms primitive_minors_sq_le
#print axioms primitive_minors_sq_lt
#print axioms signed_sums_product_le
#print axioms signed_sums_product_lt
#print axioms difference_product_le
#print axioms zero_sum_primitive_abs_product_lt

end MagicSquareAxisRankLattice.Support
