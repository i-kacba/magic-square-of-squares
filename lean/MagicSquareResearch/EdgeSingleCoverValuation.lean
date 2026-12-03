import MagicSquareResearch.EdgeTwoGlobalLift

/-! Valuation arithmetic for the fourth-power refinement. -/

namespace MagicSquares.Witness.EdgeSieve

section Valuation

variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValRat p

theorem singleValNat (n : ℕ) : ord (n : ℚ) = (padicValNat p n : ℤ) := by
  rw [← Int.cast_natCast, padicValRat.of_int]
  rfl

theorem singleValNatUnit {n : ℕ} (h : ¬ p ∣ n) : ord (n : ℚ) = 0 := by
  rw [singleValNat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]

theorem singleValNatSquarefree {n : ℕ} (h : Squarefree n) : 0 ≤ ord (n : ℚ) ∧ ord (n : ℚ) ≤ 1 := by
  rw [singleValNat]
  refine ⟨by positivity, ?_⟩
  have hn : n ≠ 0 := fun hzero => not_squarefree_zero (hzero ▸ h)
  by_contra! h₂
  have hd : p^2 ∣ n := (padicValNat_dvd_iff_le hn).mpr (by omega)
  exact (Fact.out : p.Prime).ne_one (Nat.isUnit_iff.mp (h p (by simpa only [pow_two] using hd)))

theorem singleValAbs (x : ℚ) : ord |x| = ord x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), padicValRat.neg]

theorem singleValAdd {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : ord x < ord y) :
    x+y ≠ 0 ∧ ord (x+y) = ord x := by
  have hn : x+y ≠ 0 := by
    intro hz
    have e : x = -y := by linarith
    have ve : ord x = ord y := by simpa only [padicValRat.neg] using congrArg ord e
    exact h.ne ve
  exact ⟨hn,padicValRat.add_eq_of_lt hn hx hy h⟩

/-- Two nonzero affine factors whose difference is a nonzero constant. -/
def ValShift (a b D : ℤ) : Prop := min a b ≤ D ∧ (a ≠ b → min a b = D)

theorem shift_vals {x z k : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) (hk : k ≠ 0) (e : z-x=k) :
    ValShift (ord x) (ord z) (ord k) := by
  have e' : z + (-x) = k := by simpa only [sub_eq_add_neg] using e
  have h : z + (-x) ≠ 0 := e' ▸ hk
  constructor
  · have hh := padicValRat.min_le_padicValRat_add (p := p) h
    simpa only [e', padicValRat.neg, min_comm] using hh
  · intro hn
    have hh := padicValRat.add_eq_min (p := p) h hz (neg_ne_zero.mpr hx)
      (by simpa only [padicValRat.neg] using hn.symm)
    simpa only [e', padicValRat.neg, min_comm] using hh.symm

theorem unit_plus_product {x z u : ℚ} (hx : 0 < ord x) (hz : 0 ≤ ord z)
    (hu : ord u = 0) (hu' : u ≠ 0) :
    x*z + u ≠ 0 ∧ ord (x*z+u) = 0 := by
  by_cases h : z = 0
  · simpa only [h, mul_zero, zero_add] using And.intro hu' hu
  · have hn : x ≠ 0 := by intro he; simp [he] at hx
    have hv : ord u < ord (x*z) := by rw [hu,padicValRat.mul hn h]; omega
    simpa only [add_comm, hu] using singleValAdd hu' (mul_ne_zero hn h) hv

theorem singleValTest {A y : ℚ} (hA : A ≠ 0) (hy : y ≠ 0)
    (hl : ord A < ord y) (hs : IsSquare (50+2*|A/(2*y)|)) :
    (ord A-ord y)%2 = 0 := by
  have e : 2*|A/(2*y)| = |A/y| := by
    rw [abs_div, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    field_simp [abs_ne_zero.mpr hy]
  have hv : ord |A/y| = ord A-ord y := by rw [singleValAbs, padicValRat.div hA hy]
  have hu : 0 ≤ ord 50 := by
    simpa only [Nat.cast_ofNat] using (show 0 ≤ ord ((50 : ℕ) : ℚ) by
      rw [singleValNat]; positivity)
  have he := singleValAdd (p := p) (abs_ne_zero.mpr (div_ne_zero hA hy))
    (by norm_num : (50 : ℚ) ≠ 0) (show ord |A/y| < ord 50 by omega)
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [e, add_comm] at hr
  have hh := congrArg ord hr
  rw [he.2,hv,padicValRat.pow] at hh
  omega

end Valuation

end MagicSquares.Witness.EdgeSieve
