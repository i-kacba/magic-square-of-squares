import MagicSquareResearch.EdgeBinaryQuarticCornerQuotients
import MagicSquareResearch.EdgeBinaryQuarticTransfer

/-! The retained root sign chooses a linear Gaussian factor. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open GlobalQuartet ThreePrimeResidual

theorem gaussianI_sq : gaussianI ^ 2 = (-1 : G) := by
  ext <;> norm_num [gaussianI, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem oriented_word_plus (s : Bool) (w : G) : plusRoot (orientedRoot s w) = plusRoot w := by
  cases s <;> simp [orientedRoot, plusRoot, gaussianI, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_star, Zsqrtd.im_star]
  ring

theorem oriented_word_minus (s : Bool) (w : G) :
    minusRoot (orientedRoot s w) = signInt s * minusRoot w := by
  cases s <;> simp [orientedRoot, minusRoot, signInt, gaussianI, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_star, Zsqrtd.im_star]

private theorem eval_coords {p : ℕ} (E : G →+* ZMod p) (w : G) :
    E w = (w.re : ZMod p) + (w.im : ZMod p) * E gaussianI := by
  have eq : w = (w.re : G) + (w.im : G) * gaussianI := by
    ext <;> simp [gaussianI, Zsqrtd.re_add, Zsqrtd.im_add]
  conv_lhs => rw [eq]
  simp

private theorem eval_norm {p : ℕ} (E : G →+* ZMod p) (w : G) :
    E w * E (star w) = (normZ w : ZMod p) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, ← normZ_eq, map_intCast]

private theorem eval_i_sq {p : ℕ} (E : G →+* ZMod p) : (E gaussianI)^2 = -1 := by
  rw [← map_pow, gaussianI_sq, map_neg, map_one]

private theorem surviving_roots {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p)
    {w : G} (n : (normZ w : ZMod p) = 0) (e : E w ≠ 0) :
    E w = (1 + E gaussianI) * (plusRoot w : ZMod p) ∧
      (minusRoot w : ZMod p) = E gaussianI * (plusRoot w : ZMod p) := by
  have z : E (star w) = 0 := (mul_eq_zero.mp ((eval_norm E w).trans n)).resolve_left e
  rw [eval_coords] at z
  simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at z
  rw [eval_coords]
  simp only [plusRoot, minusRoot, Int.cast_add, Int.cast_sub]
  constructor
  · linear_combination -(E gaussianI) * z - (w.im : ZMod p) * eval_i_sq E
  · linear_combination z - (E gaussianI) * z - (w.im : ZMod p) * eval_i_sq E

private theorem cast_sign_sq {p : ℕ} (s : Bool) : (signInt s : ZMod p)^2 = 1 := by
  cases s <;> simp [signInt]

/-- At the component where the oriented words survive, the transverse
signed product selects the factor. The coefficient uses the one shared
set of signs and only the second bit of the endpoint class. -/
theorem signed_linear_factor_ratio {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p)
    (w : Fin 4 → G) (s : Bool × Bool) (sa sc : Bool) {g x y : G}
    (hx : w 0 = g * x) (hy : orientedRoot s.1 (w 1) = g * y)
    (ng : E g ≠ 0) (nx : E x ≠ 0) (ny : E y ≠ 0)
    (n : ∀ j, (normZ (w j) : ZMod p) = 0)
    (ez : E (orientedRoot s.2 (w 3)) ≠ 0)
    (offset3 : (ThreePrimeResidual.offset (w 3) : ZMod p) =
      2 * (ThreePrimeResidual.offset (w 0) : ZMod p))
    (offset1 : (ThreePrimeResidual.offset (w 1) : ZMod p) =
      -(ThreePrimeResidual.offset (w 0) : ZMod p)) :
    let A : ZMod p := ((signInt sa * edgeProduct w : ℤ) : ZMod p)
    let C : ZMod p := ((signInt sc * plusCorners w : ℤ) : ZMod p)
    (E x) * A =
      -((signInt sa : ZMod p) * (signInt sc : ZMod p) * (signInt s.2 : ZMod p)) *
        (E gaussianI * E y) * C := by
  intro A C
  let I := E gaussianI
  let X (j : Fin 4) : ZMod p := plusRoot (w j)
  let Y (j : Fin 4) : ZMod p := minusRoot (w j)
  let sa' : ZMod p := signInt sa
  let sc' : ZMod p := signInt sc
  let ss : ZMod p := signInt s.2
  have H0 : E (w 0) ≠ 0 := by rw [hx, map_mul]; exact mul_ne_zero ng nx
  have H1 : E (orientedRoot s.1 (w 1)) ≠ 0 := by rw [hy, map_mul]; exact mul_ne_zero ng ny
  obtain ⟨ex, _⟩ := surviving_roots E (n 0) H0
  obtain ⟨ey, _⟩ := surviving_roots E (by rw [oriented_root_norm]; exact n 1) H1
  obtain ⟨_, e3⟩ := surviving_roots E (by rw [oriented_root_norm]; exact n 3) ez
  rw [oriented_word_plus] at ey
  conv_lhs at ey => rw [hy, map_mul]
  conv_lhs at ex => rw [hx, map_mul]
  rw [oriented_word_plus, oriented_word_minus, Int.cast_mul] at e3
  change E g * E x = (1 + I) * X 0 at ex
  change E g * E y = (1 + I) * X 1 at ey
  change ss * Y 3 = I * X 3 at e3
  have e3' : Y 3 = ss * (I * X 3) :=
    calc
      Y 3 = ss * (ss * Y 3) := by rw [← mul_assoc, ← pow_two, cast_sign_sq]; ring
      _ = _ := by rw [e3]
  have sq (j : Fin 4) :
      X j ^ 2 = (ThreePrimeResidual.offset (w j) : ZMod p) := by
    simpa [X, n j] using congrArg (fun z : ℤ => (z : ZMod p)) (word_square_roots (w j)).1
  have squared3 : X 3 ^ 2 = 2 * X 0 ^ 2 := by rw [sq, sq, offset3]
  have squared1 : X 1 ^ 2 = -(X 0 ^ 2) := by rw [sq, sq, offset1]
  have a : A = sa' * X 3 * Y 3 := by simp [A, sa', X, Y, edgeProduct, mul_assoc]
  have c : C = sc' * (2 * X 0 * X 1) := by simp [C, sc', X, plusCorners]
  change E x * A = -(sa' * sc' * ss) * (I * E y) * C
  rw [a, c, e3']
  apply mul_left_cancel₀ ng
  calc
    _ = (E g * E x) * (sa' * X 3 * (ss * (I * X 3))) := by ring
    _ = (1 + I) * X 0 * (sa' * X 3 * (ss * (I * X 3))) := by rw [ex]
    _ = -(sa' * ss) * I * ((1 + I) * X 1) * (2 * X 0 * X 1) := by
      linear_combination ((1 + I) * X 0 * sa' * ss * I) * squared3 +
        (2 * (1 + I) * X 0 * sa' * ss * I) * squared1
    _ = _ := by
      rw [← ey]
      have h : sc'^2 = 1 := cast_sign_sq sc
      linear_combination (E g * E y * sa' * ss * I * (2 * X 0 * X 1)) * h


/-- With this convention the sign \(+1\) selects \(x-iy\). -/
def linearFactor (b : Bool) (x y : G) : G := x - (signInt b : G) * gaussianI * y

theorem linear_factor_product (b : Bool) (x y : G) :
    linearFactor b x y * linearFactor (!b) x y = x^2 + y^2 := by
  have H : gaussianI ^ 2 = (-1 : G) := gaussianI_sq
  cases b <;> simp [linearFactor, signInt] <;> linear_combination -(y^2) * H

private theorem factor_eval {p : ℕ} (E : G →+* ZMod p) (b : Bool) (x y : G) :
    E (linearFactor b x y) = E x - (signInt b : ZMod p) * E gaussianI * E y := by
  simp [linearFactor]

private theorem factor_eval_star {p : ℕ} (E : G →+* ZMod p) (b : Bool) (x y : G) :
    E (star (linearFactor b x y)) =
      E (star x) + (signInt b : ZMod p) * E gaussianI * E (star y) := by
  have si : star gaussianI = -gaussianI := by ext <;> simp [gaussianI]
  have sg : star (signInt b : G) = (signInt b : G) := by cases b <;> simp [signInt]
  simp [linearFactor, star_mul, si, sg, sub_eq_add_neg, mul_comm, mul_assoc,
    mul_left_comm]

/-- Equality in the surviving component forces the same signed ratio in
the conjugate component, when the image of the imaginary unit changes
sign. The opposite factor has norm prime to the residue characteristic. -/
theorem linear_factor_conjugate {p : ℕ} [Fact p.Prime] (E : G →+* ZMod p)
    (b : Bool) {x y : G} (two : (2 : ZMod p) ≠ 0)
    (norm : normZ x = normZ y) (ny : (normZ y : ZMod p) ≠ 0)
    (sel : E x = (signInt b : ZMod p) * E gaussianI * E y) :
    E (star x) = -((signInt b : ZMod p) * E gaussianI) * E (star y) ∧
      (normZ (linearFactor (!b) x y) : ZMod p) ≠ 0 := by
  let t := (signInt b : ZMod p) * E gaussianI
  have tt : t^2 = -1 := by dsimp [t]; rw [mul_pow, cast_sign_sq, eval_i_sq, one_mul]
  have tn : t ≠ 0 := by intro z; simp [z] at tt
  have y0 : E y ≠ 0 := fun h => ny (by rw [← eval_norm, h, zero_mul])
  have y1 : E (star y) ≠ 0 := fun h => ny (by rw [← eval_norm, h, mul_zero])
  have h : E x * E (star x) = E y * E (star y) := by rw [eval_norm, eval_norm, norm]
  change E x = t * E y at sel
  rw [sel] at h
  have h' : E (star x) = -t * E (star y) := by
    apply mul_left_cancel₀ (mul_ne_zero tn y0)
    linear_combination h + E y * E (star y) * tt
  have sn : (signInt (!b) : ZMod p) * E gaussianI = -t := by
    cases b <;> simp [signInt, t]
  refine ⟨h', ?_⟩
  rw [← eval_norm, factor_eval, factor_eval_star, sn, sel, h']
  have same (a : ZMod p) : t*a - -t*a = 2*t*a := by ring
  have opp (a : ZMod p) : -t*a + -t*a = -(2*t*a) := by ring
  rw [same, opp]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two tn) y0)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two tn) y1))

/-- If every prime of a rational divisor selects one factor, all of its
prime-power depth divides that factor as a Gaussian integer. -/
theorem rational_dvd_linear_factor {M : ℕ} {x y : G} (b : Bool)
    (norm : normZ x = normZ y) (divisor : (M : G) ∣ x^2+y^2)
    (localSign : ∀ p : ℕ, p.Prime → p ∣ M →
      ∃ E : G →+* ZMod p,
        (2 : ZMod p) ≠ 0 ∧ (normZ y : ZMod p) ≠ 0 ∧
        E x = (signInt b : ZMod p) * E gaussianI * E y) :
    (M : G) ∣ linearFactor b x y := by
  have hc : M.Coprime (normZ (linearFactor (!b) x y)).natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp pm pn
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, two, ny, sel⟩ := localSign p hp pm
    exact ((linear_factor_conjugate E b two norm ny sel).2
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr pn))).elim
  have cop : IsCoprime (M : G) (linearFactor (!b) x y) := by
    apply Physical.Binary.cop_gauss
    have H : normZ (M : G) = (M : ℤ)^2 := by
      simp only [normZ, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
        zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [H, Int.natAbs_pow, Int.natAbs_natCast]
    exact hc.pow_left 2
  rw [← linear_factor_product b] at divisor
  exact cop.dvd_of_dvd_mul_right divisor

#print axioms signed_linear_factor_ratio
#print axioms linear_factor_conjugate
#print axioms rational_dvd_linear_factor

end MagicSquareCenter.EdgeBinaryQuartic

