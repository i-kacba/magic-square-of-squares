import Mathlib

/-! Finite branch supports for the restrictions of the six elliptic coordinates to lines.
The field can be complex. The inequalities used for exceptional and horizontal-parameter
lines enter through explicit nonvanishing hypotheses, verified separately over the reals. -/

namespace SixAxisLines

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def exceptional (v : K) : Prop := v = -1 ∨ v = 0 ∨ v = 1

def triple (c d : K) : Finset K := {c - d, c, c + d}

theorem triple_sum (c d : K) (hd : d ≠ 0) : ∑ x ∈ triple c d, x = 3 * c := by
  have h₁ : c - d ≠ c := by intro h; apply hd; linear_combination -h
  have h₂ : c - d ≠ c + d := by intro h; apply hd; linear_combination -h / 2
  have h₃ : c ≠ c + d := by intro h; apply hd; linear_combination -h
  rw [triple, Finset.sum_insert (by simp [h₁, h₂]), Finset.sum_insert (by simp [h₃]),
    Finset.sum_singleton]
  ring

theorem triple_square_sum (c d : K) (hd : d ≠ 0) :
    ∑ x ∈ triple c d, x ^ 2 = 3 * c ^ 2 + 2 * d ^ 2 := by
  have h₁ : c - d ≠ c := by intro h; apply hd; linear_combination -h
  have h₂ : c - d ≠ c + d := by intro h; apply hd; linear_combination -h / 2
  have h₃ : c ≠ c + d := by intro h; apply hd; linear_combination -h
  rw [triple, Finset.sum_insert (by simp [h₁, h₂]), Finset.sum_insert (by simp [h₃]),
    Finset.sum_singleton]
  ring

theorem triple_eq_invariants {c d c' d' : K} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (h : triple c d = triple c' d') : c = c' ∧ d ^ 2 = d' ^ 2 := by
  have hc : 3 * c = 3 * c' := by rw [← triple_sum c d hd, h, triple_sum c' d' hd']
  have hc' : c = c' := by linear_combination hc / 3
  have hs : 3 * c ^ 2 + 2 * d ^ 2 = 3 * c' ^ 2 + 2 * d' ^ 2 := by
    rw [← triple_square_sum c d hd, h, triple_square_sum c' d' hd']
  refine ⟨hc', ?_⟩
  rw [hc'] at hs
  linear_combination hs / 2

def scaledTriple (v a : K) : Finset K := triple (-v / a) (1 / a)

omit [CharZero K] in
theorem zero_mem_scaledTriple {v a : K} (ha : a ≠ 0) :
    0 ∈ scaledTriple v a ↔ exceptional v := by
  simp only [scaledTriple, triple, Finset.mem_insert, Finset.mem_singleton,
    ← sub_div, ← add_div, eq_comm (a := (0 : K)), div_eq_zero_iff, ha, or_false, exceptional]
  constructor <;> rintro (h | h | h)
  · exact Or.inl (by linear_combination -h)
  · exact Or.inr (Or.inl (by linear_combination -h))
  · exact Or.inr (Or.inr (by linear_combination -h))
  · exact Or.inl (by linear_combination -h)
  · exact Or.inr (Or.inl (by linear_combination -h))
  · exact Or.inr (Or.inr (by linear_combination -h))

theorem scaledTriple_eq_invariants {v a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : scaledTriple v a = scaledTriple v b) :
    (v ≠ 0 → a = b) ∧ (a = b ∨ a = -b) := by
  have ⟨hc, hs⟩ := triple_eq_invariants (one_div_ne_zero ha) (one_div_ne_zero hb) h
  refine ⟨?_, ?_⟩
  · intro hv
    have hh := (div_eq_div_iff ha hb).mp hc
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hv) hh).symm
  · have hh := (div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)).mp
      (by simpa only [div_pow, one_pow] using hs)
    have hsq : a ^ 2 = b ^ 2 := by simpa [eq_comm] using hh
    have hf : (a - b) * (a + b) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)

def rowSupport (u v i : K) : Finset K := scaledTriple v (u + i)

def columnSupport (u v j : K) : Finset K :=
  insert 0 ((scaledTriple u (v + j)).image fun x => x⁻¹)

theorem rowSupport_ne {u v i i' : K} (hi : u + i ≠ 0) (hi' : u + i' ≠ 0)
    (hv : v ≠ 0) (hii : i ≠ i') : rowSupport u v i ≠ rowSupport u v i' := by
  intro h
  have he := (scaledTriple_eq_invariants hi hi' h).1 hv
  exact hii (add_left_cancel he)

omit [CharZero K] in
theorem rowSupport_ne_columnSupport {u v i j : K} (hi : u + i ≠ 0)
    (hv : ¬ exceptional v) : rowSupport u v i ≠ columnSupport u v j := by
  intro h
  apply hv
  have hm : (0 : K) ∈ rowSupport u v i := by
    rw [h, columnSupport]
    exact Finset.mem_insert_self _ _
  exact (zero_mem_scaledTriple hi).mp hm

theorem columnSupport_eq_invariants {u v j j' : K} (hj : v + j ≠ 0)
    (hj' : v + j' ≠ 0) (h : columnSupport u v j = columnSupport u v j') :
    (u ≠ 0 → j = j') ∧ (j = j' ∨ (v + j) = -(v + j')) := by
  have he : scaledTriple u (v + j) = scaledTriple u (v + j') := by
    ext x
    by_cases hx : x = 0
    · subst x
      rw [zero_mem_scaledTriple hj, zero_mem_scaledTriple hj']
    · have hmem {z : K} :
          x⁻¹ ∈ columnSupport u v z ↔ x ∈ scaledTriple u (v + z) := by
        simp [columnSupport, inv_ne_zero hx, Finset.mem_image]
      rw [← hmem (z := j), h, hmem]
  have hi := scaledTriple_eq_invariants hj hj' he
  refine ⟨fun hu => add_left_cancel (hi.1 hu), ?_⟩
  exact hi.2.imp add_left_cancel id

theorem columnSupport_ne_of_slope {u v j j' : K} (hj : v + j ≠ 0)
    (hj' : v + j' ≠ 0) (hu : u ≠ 0) (hjj : j ≠ j') :
    columnSupport u v j ≠ columnSupport u v j' :=
  fun h => hjj ((columnSupport_eq_invariants hj hj' h).1 hu)

theorem columnSupport_ne_of_no_opposites {u v j j' : K} (hj : v + j ≠ 0)
    (hj' : v + j' ≠ 0) (hopp : v + j ≠ -(v + j')) (hjj : j ≠ j') :
    columnSupport u v j ≠ columnSupport u v j' :=
  fun h => ((columnSupport_eq_invariants hj hj' h).2).elim hjj hopp

def verticalRowSupport (t i : K) : Finset K := triple (-(i * t)) 1

def verticalColumnSupport (t j : K) : Finset K := triple (-j) t

theorem verticalRowSupport_ne {t i i' : K} (ht : t ≠ 0) (hii : i ≠ i') :
    verticalRowSupport t i ≠ verticalRowSupport t i' := by
  intro h
  have hc := (triple_eq_invariants one_ne_zero one_ne_zero h).1
  exact hii (mul_right_cancel₀ ht (neg_injective hc))

theorem verticalColumnSupport_ne {t j j' : K} (ht : t ≠ 0) (hjj : j ≠ j') :
    verticalColumnSupport t j ≠ verticalColumnSupport t j' := by
  intro h
  exact hjj (neg_injective (triple_eq_invariants ht ht h).1)

theorem verticalRowSupport_ne_columnSupport {t i j : K}
    (ht : t ≠ 0) (h₁ : t ≠ 1) (h₂ : t ≠ -1) :
    verticalRowSupport t i ≠ verticalColumnSupport t j := by
  intro h
  have hs := (triple_eq_invariants one_ne_zero ht h).2
  have hf : (t - 1) * (t + 1) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp hf with h | h
  · exact h₁ (sub_eq_zero.mp h)
  · exact h₂ (eq_neg_of_add_eq_zero_left h)

theorem exceptional_no_opposite_shifts {v j j' : ℝ} (hv : 1 < |v|)
    (hj : |j| ≤ 1) (hj' : |j'| ≤ 1) :
    v + j ≠ 0 ∧ v + j ≠ -(v + j') := by
  rcases lt_or_gt_of_ne (show v ≠ 0 by intro h; rw [h, abs_zero] at hv; linarith) with h | h
  · rw [abs_of_neg h] at hv
    have h₁ := (abs_le.mp hj).2
    have h₂ := (abs_le.mp hj').2
    exact ⟨by linarith, by linarith⟩
  · rw [abs_of_pos h] at hv
    have h₁ := (abs_le.mp hj).1
    have h₂ := (abs_le.mp hj').1
    exact ⟨by linarith, by linarith⟩

omit [CharZero K] [DecidableEq K] in
theorem transpose_line (r t u v : K) (ht : t ≠ 0) :
    r = u * t + v ↔ r / t = v * (1 / t) + u := by
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · field_simp at h
    linear_combination h

#print axioms rowSupport_ne
#print axioms rowSupport_ne_columnSupport
#print axioms columnSupport_ne_of_slope
#print axioms columnSupport_ne_of_no_opposites
#print axioms verticalRowSupport_ne
#print axioms verticalColumnSupport_ne
#print axioms verticalRowSupport_ne_columnSupport
#print axioms exceptional_no_opposite_shifts
#print axioms transpose_line

end SixAxisLines

/-! Odd finite orders detect differences of square classes for
\(f((as+b)/(cs+d))\), where \(f(X)=X^3-X\) and \(ad-bc\ne0\). -/

namespace SixAxisLines

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev fraction (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

private theorem fraction_ne_zero {p : K[X]} (hp : p ≠ 0) : fraction p ≠ 0 := by
  intro h
  apply hp
  apply RatFunc.algebraMap_injective
  simpa only [map_zero] using h

/-- A square quotient has equal root-multiplicity parities in its numerator and denominator. -/
theorem square_quotient_parity {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : IsSquare (fraction p / fraction q)) (x : K) :
    rootMultiplicity x p % 2 = rootMultiplicity x q % 2 := by
  obtain ⟨z, hz⟩ := hs
  have hz₀ : z ≠ 0 := by
    intro he
    have hm : fraction p ≠ 0 := fraction_ne_zero hp
    have hq' : fraction q ≠ 0 := fraction_ne_zero hq
    exact (div_ne_zero hm hq') (by simpa [he] using hz)
  have hn := RatFunc.num_ne_zero hz₀
  have hd := RatFunc.denom_ne_zero z
  have hmk : RatFunc.mk p q =
      RatFunc.mk (z.num * z.num) (z.denom * z.denom) := by
    rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, map_mul, map_mul, ← div_mul_div_comm,
      RatFunc.num_div_denom]
    exact hz
  have he := (RatFunc.mk_eq_mk hq (mul_ne_zero hd hd)).mp hmk
  have hr := congrArg (rootMultiplicity x) he
  rw [rootMultiplicity_mul (mul_ne_zero hp (mul_ne_zero hd hd)),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hn hn) hq),
    rootMultiplicity_mul (mul_ne_zero hd hd), rootMultiplicity_mul (mul_ne_zero hn hn)] at hr
  omega

def affinePoly (a b : K) : K[X] := C a * X + C b

private theorem affinePoly_ne_zero_of_det {a b c d : K} (h : a * d - b * c ≠ 0) :
    affinePoly a b ≠ 0 := by
  intro hp
  have ha : a = 0 := by
    simpa [affinePoly, coeff_add, coeff_C_mul] using congrArg (fun p : K[X] => p.coeff 1) hp
  have hb : b = 0 := by
    simpa [affinePoly] using congrArg (fun p : K[X] => p.eval 0) hp
  simp [ha, hb] at h

private theorem affinePoly_rootMultiplicity [DecidableEq K] {a b x : K}
    (h : affinePoly a b ≠ 0) :
    rootMultiplicity x (affinePoly a b) = if a * x + b = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro he
      simp [affinePoly, he] at h
    simp [affinePoly, hb, rootMultiplicity_C]
  · have hfac : affinePoly a b = C a * (X - C (-b / a)) := by
      rw [affinePoly, mul_sub, ← C_mul]
      have he : a * (-b / a) = -b := by field_simp
      rw [he, map_neg, sub_neg_eq_add]
    have hroot : a * x + b = 0 ↔ x = -b / a := by
      rw [eq_div_iff ha]
      constructor <;> intro he
      · linear_combination he
      · linear_combination he
    rw [hfac, rootMultiplicity_mul (by rwa [← hfac]), rootMultiplicity_C, zero_add]
    simp [rootMultiplicity_X_sub_C, hroot]

/-- Multiplication by the fourth power of the denominator reduces the
Möbius radicand to this product of four affine polynomials. -/
def branchPoly (a b c d : K) : K[X] :=
  affinePoly a b * affinePoly (a - c) (b - d) * affinePoly (a + c) (b + d) * affinePoly c d

def mobiusRadicand (a b c d : K) : RatFunc K :=
  let X := fraction (affinePoly a b) / fraction (affinePoly c d)
  X ^ 3 - X

/-- The finite preimages of 0, ±1 and infinity under the abscissa map. -/
abbrev branchAt (a b c d x : K) : Prop :=
  a * x + b = 0 ∨ a * x + b = c * x + d ∨ a * x + b = -(c * x + d) ∨ c * x + d = 0

private theorem branchFactors_ne_zero {a b c d : K} (h : a * d - b * c ≠ 0) :
    affinePoly a b ≠ 0 ∧ affinePoly (a - c) (b - d) ≠ 0 ∧
      affinePoly (a + c) (b + d) ≠ 0 ∧ affinePoly c d ≠ 0 := by
  refine ⟨affinePoly_ne_zero_of_det h, ?_, ?_, ?_⟩
  · apply affinePoly_ne_zero_of_det (c := c) (d := d)
    convert h using 1; ring
  · apply affinePoly_ne_zero_of_det (c := c) (d := d)
    convert h using 1; ring
  · apply affinePoly_ne_zero_of_det (c := a) (d := b)
    intro he
    apply h
    linear_combination -he

theorem branchPoly_ne_zero {a b c d : K} (h : a * d - b * c ≠ 0) :
    branchPoly a b c d ≠ 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := branchFactors_ne_zero h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₂) h₃

theorem branchPoly_order [CharZero K] [DecidableEq K] {a b c d : K}
    (h : a * d - b * c ≠ 0) (x : K) :
    rootMultiplicity x (branchPoly a b c d) = if branchAt a b c d x then 1 else 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := branchFactors_ne_zero h
  have hdisjoint : ¬ (a * x + b = 0 ∧ c * x + d = 0) := by
    rintro ⟨ha, hc⟩
    exact h (by linear_combination a * hc - c * ha)
  have hminus : (a - c) * x + (b - d) = 0 ↔ a * x + b = c * x + d := by
    constructor <;> intro he <;> linear_combination he
  have hplus : (a + c) * x + (b + d) = 0 ↔ a * x + b = -(c * x + d) := by
    constructor <;> intro he <;> linear_combination he
  rw [branchPoly, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₂) h₃),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h₀ h₁) h₂),
    rootMultiplicity_mul (mul_ne_zero h₀ h₁), affinePoly_rootMultiplicity h₀,
    affinePoly_rootMultiplicity h₁, affinePoly_rootMultiplicity h₂,
    affinePoly_rootMultiplicity h₃]
  simp only [hminus, hplus]
  by_cases hz : a * x + b = 0
  · have hd : c * x + d ≠ 0 := fun h' => hdisjoint ⟨hz, h'⟩
    have hm : a * x + b ≠ c * x + d := fun h' => hd (by linear_combination hz - h')
    have hp : a * x + b ≠ -(c * x + d) := fun h' => hd (by linear_combination h' - hz)
    have hb : branchAt a b c d x := Or.inl hz
    simp only [if_pos hz, if_neg hm, if_neg hp, if_neg hd, if_pos hb, Nat.add_zero]
  by_cases hm : a * x + b = c * x + d
  · have hd : c * x + d ≠ 0 := fun h' => hz (by linear_combination hm + h')
    have hp : a * x + b ≠ -(c * x + d) := fun h' => hd (by linear_combination (h' - hm) / 2)
    have hb : branchAt a b c d x := Or.inr (Or.inl hm)
    simp only [if_neg hz, if_pos hm, if_neg hp, if_neg hd, if_pos hb, Nat.zero_add, Nat.add_zero]
  by_cases hp : a * x + b = -(c * x + d)
  · have hd : c * x + d ≠ 0 := fun h' => hz (by linear_combination hp - h')
    have hb : branchAt a b c d x := Or.inr (Or.inr (Or.inl hp))
    simp only [if_neg hz, if_neg hm, if_pos hp, if_neg hd, if_pos hb, Nat.zero_add, Nat.add_zero]
  by_cases hd : c * x + d = 0
  · have hb : branchAt a b c d x := Or.inr (Or.inr (Or.inr hd))
    simp only [if_neg hz, if_neg hm, if_neg hp, if_pos hd, if_pos hb, Nat.zero_add]
  · have hb : ¬ branchAt a b c d x := by unfold branchAt; tauto
    simp only [if_neg hz, if_neg hm, if_neg hp, if_neg hd, if_neg hb, Nat.zero_add]

private theorem mobiusRadicand_mul_pow_four {a b c d : K} (h : a * d - b * c ≠ 0) :
    mobiusRadicand a b c d * fraction (affinePoly c d) ^ 4 =
      fraction (branchPoly a b c d) := by
  have hd : fraction (affinePoly c d) ≠ 0 :=
    fraction_ne_zero (branchFactors_ne_zero h).2.2.2
  have hminus : affinePoly (a - c) (b - d) = affinePoly a b - affinePoly c d := by
    simp only [affinePoly, map_sub]
    ring
  have hplus : affinePoly (a + c) (b + d) = affinePoly a b + affinePoly c d := by
    simp only [affinePoly, map_add]
    ring
  rw [branchPoly, hminus, hplus]
  simp only [mobiusRadicand, map_mul, map_sub, map_add]
  field_simp [hd]
  ring

/-- Any finite branch point proves that the actual rational radicand is not a square. -/
theorem mobiusRadicand_not_square [CharZero K] [DecidableEq K] {a b c d x : K}
    (h : a * d - b * c ≠ 0) (hx : branchAt a b c d x) :
    ¬ IsSquare (mobiusRadicand a b c d) := by
  rintro ⟨z, hz⟩
  have hs : IsSquare (fraction (branchPoly a b c d) / fraction 1) := by
    refine ⟨z * fraction (affinePoly c d) ^ 2, ?_⟩
    have hone : fraction (1 : K[X]) = 1 := map_one _
    rw [hone, div_one, ← mobiusRadicand_mul_pow_four h, hz]
    ring
  have hp := square_quotient_parity (branchPoly_ne_zero h) one_ne_zero hs x
  rw [branchPoly_order h, if_pos hx] at hp
  rw [← C_1, rootMultiplicity_C] at hp
  omega

/-- Equal square classes of the actual radicands force identical finite branch supports. -/
theorem mobiusRadicand_square_quotient_branch [CharZero K] [DecidableEq K]
    {a b c d e f g h : K} (h₁ : a * d - b * c ≠ 0) (h₂ : e * h - f * g ≠ 0)
    (hs : IsSquare (mobiusRadicand a b c d / mobiusRadicand e f g h)) (x : K) :
    branchAt a b c d x ↔ branchAt e f g h x := by
  obtain ⟨z, hz⟩ := hs
  have hm : IsSquare (fraction (branchPoly a b c d) / fraction (branchPoly e f g h)) := by
    refine ⟨z * (fraction (affinePoly c d) / fraction (affinePoly g h)) ^ 2, ?_⟩
    rw [← mobiusRadicand_mul_pow_four h₁, ← mobiusRadicand_mul_pow_four h₂,
      ← div_mul_div_comm, hz, ← div_pow]
    ring
  have hp := square_quotient_parity (branchPoly_ne_zero h₁) (branchPoly_ne_zero h₂) hm x
  rw [branchPoly_order h₁, branchPoly_order h₂] at hp
  by_cases hx : branchAt a b c d x <;> by_cases hy : branchAt e f g h x <;>
    simp [hx, hy] at hp ⊢

#print axioms square_quotient_parity
#print axioms branchPoly_order
#print axioms mobiusRadicand_not_square
#print axioms mobiusRadicand_square_quotient_branch

end

end SixAxisLines

namespace SixAxisLines

section SupportBridge

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

omit [CharZero K] in
theorem affine_branch_support {a b d x : K} (ha : a ≠ 0) (hd : d ≠ 0) :
    x ∈ triple (-b / a) (d / a) ↔ branchAt a b 0 d x := by
  have hzero : x = -b / a ↔ a * x + b = 0 := by
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  have hneg : x = -b / a - d / a ↔ a * x + b = -d := by
    rw [← sub_div, eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  have hpos : x = -b / a + d / a ↔ a * x + b = d := by
    rw [← add_div, eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  simp only [triple, Finset.mem_insert, Finset.mem_singleton,
    branchAt, zero_mul, zero_add, hd, or_false, hzero, hneg, hpos]
  tauto

omit [CharZero K] in
theorem row_branch_support {u v i x : K} (hi : u + i ≠ 0) :
    x ∈ rowSupport u v i ↔ branchAt (u + i) v 0 1 x :=
  affine_branch_support hi one_ne_zero

omit [CharZero K] in
theorem column_branch_support {u v j x : K} (hj : v + j ≠ 0) :
    x ∈ columnSupport u v j ↔ branchAt u (v + j) 1 0 x := by
  by_cases hx : x = 0
  · subst x
    simp [columnSupport, branchAt]
  · have hinv : x ∈ (scaledTriple u (v + j)).image (fun y => y⁻¹) ↔
        x⁻¹ ∈ scaledTriple u (v + j) := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa
      · intro hm
        exact ⟨x⁻¹, hm, inv_inv x⟩
    have hscale (k : K) : (v + j) * x⁻¹ + u = k ↔ u * x + (v + j) = k * x := by
      constructor <;> intro h
      · field_simp [hx] at h
        linear_combination h
      · field_simp [hx]
        linear_combination h
    rw [columnSupport, Finset.mem_insert, hinv]
    change (x = 0 ∨ x⁻¹ ∈ triple (-u / (v + j)) (1 / (v + j))) ↔ _
    rw [affine_branch_support hj one_ne_zero]
    simp [branchAt, hx, hscale]

omit [CharZero K] in
theorem vertical_row_branch_support (τ i x : K) :
    x ∈ verticalRowSupport τ i ↔ branchAt 1 (i * τ) 0 1 x := by
  simpa [verticalRowSupport] using
    (affine_branch_support (a := (1 : K)) (b := i * τ) (x := x) one_ne_zero one_ne_zero)

omit [CharZero K] in
theorem vertical_column_branch_support {τ j x : K} (hτ : τ ≠ 0) :
    x ∈ verticalColumnSupport τ j ↔ branchAt 1 j 0 τ x := by
  simpa [verticalColumnSupport] using
    (affine_branch_support (a := (1 : K)) (b := j) (x := x) one_ne_zero hτ)

/-- The finite support comparison applies to the actual functions in the function field. -/
theorem square_quotient_forces_same_support
    {a b c d e f g h : K} {S T : Finset K}
    (h₁ : a * d - b * c ≠ 0) (h₂ : e * h - f * g ≠ 0)
    (hS : ∀ x, x ∈ S ↔ branchAt a b c d x) (hT : ∀ x, x ∈ T ↔ branchAt e f g h x)
    (hs : IsSquare (mobiusRadicand a b c d / mobiusRadicand e f g h)) :
    S = T :=
  Finset.ext fun x => (hS x).trans ((mobiusRadicand_square_quotient_branch h₁ h₂ hs x).trans
    (hT x).symm)

end SupportBridge

theorem abs_gt_one_of_endpoint_sign {v : ℝ}
    (h : (0 < v - 1 ∧ 0 < v + 1) ∨ (v - 1 < 0 ∧ v + 1 < 0)) :
    1 < |v| := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · rw [abs_of_pos (by linarith : 0 < v)]
    linarith
  · rw [abs_of_neg (by linarith : v < 0)]
    linarith

section Characters

variable {ι G K M : Type*} [Fintype ι] [MulOneClass G] [Field K]
  [AddCommGroup M] [Module K M]

/-- Nonzero vectors with distinct simultaneous characters are linearly independent. -/
theorem character_coefficients_zero (χ : ι → G →* K) (hχ : Function.Injective χ)
    (ρ : G → M →ₗ[K] M) (ω : ι → M) (hω : ∀ k, ω k ≠ 0)
    (heig : ∀ g k, ρ g (ω k) = χ k g • ω k) (α : ι → K)
    (hrel : ∑ k, α k • ω k = 0) : ∀ k, α k = 0 := by
  intro k
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K (hω k)
  have hl : LinearIndependent K (fun j => (χ j : G → K)) :=
    (linearIndependent_monoidHom G K).comp χ hχ
  have hz : (∑ j, (α j * ℓ (ω j)) • (χ j : G → K)) = 0 := by
    ext g
    have hg := congrArg (fun w => ℓ (ρ g w)) hrel
    simp only [map_sum, map_smul, map_zero, heig, smul_eq_mul] at hg
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc,
      mul_comm] using hg
  have hcoe := (Fintype.linearIndependent_iff.mp hl) _ hz k
  simpa [hℓ] using hcoe

end Characters

#print axioms row_branch_support
#print axioms column_branch_support
#print axioms vertical_row_branch_support
#print axioms vertical_column_branch_support
#print axioms square_quotient_forces_same_support
#print axioms abs_gt_one_of_endpoint_sign
#print axioms character_coefficients_zero

end SixAxisLines
