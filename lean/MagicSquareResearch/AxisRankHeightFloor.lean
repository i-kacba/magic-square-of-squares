import MagicSquareResearch.AxisRankHeightLimit

/-! A lower bound for the height using the denominator of the first double
and the numerator of the second. -/
namespace AxisRankDuplication

open Filter
open scoped Topology

/-- At the primes 2 and 3, the square part of the normalized triangle
area absorbs each prime that is absent from the squarefree step. -/
def rootFactor (n : ℕ) : ℕ :=
  (if Odd n then 2 else 1) * (if 3 ∣ n then 1 else 3)

def denominatorFloor (n : ℕ) : ℕ := 4 * n * (rootFactor n)^2

def heightRadicand (n : ℕ) : ℕ :=
  (denominatorFloor n + 1)^2 + (denominatorFloor n)^2

theorem three_dvd_area (A B : ℕ) : 3 ∣ area A B := by
  have residues : ∀ a b : ZMod 3, a*b*(a^2-b^2)=0 := by decide
  have hz : (3:ℤ) ∣ (A:ℤ)*B*((A:ℤ)^2-(B:ℤ)^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact residues _ _
  have hab := area_eq_natAbs (A:ℤ) B
  simp only [Int.natAbs_natCast] at hab
  rw [hab]
  exact_mod_cast Int.dvd_natAbs.mpr hz

theorem rootFactor_dvd {A B n s : ℕ} (sf : Squarefree n) (eq : area A B = n*s^2) :
    cancellation A B * rootFactor n ∣ s := by
  obtain ⟨hg, h2⟩ := cancellation_dvd_squarepart sf eq
  have h3 (hn : ¬ 3 ∣ n) : 3 ∣ s := by
    have ha := three_dvd_area A B
    rw [eq] at ha
    exact Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp ha).resolve_left hn)
  have gs : cancellation A B = 1 ∨ cancellation A B = 2 := by
    unfold cancellation
    split <;> simp
  by_cases ho : Odd n
  · have two := h2 ho
    by_cases ht : 3 ∣ n
    · simpa [rootFactor, ho, ht, mul_comm] using two
    · have three := h3 ht
      rcases gs with g | g <;> rw [g] at two ⊢ <;>
        norm_num [rootFactor, ho, ht] at two ⊢ <;> omega
  · by_cases ht : 3 ∣ n
    · simpa [rootFactor, ho, ht] using hg
    · have three := h3 ht
      rcases gs with g | g <;> rw [g] at hg ⊢ <;>
        norm_num [rootFactor, ho, ht] at hg ⊢ <;> omega

theorem first_denominator_floor {A B n s : ℕ} (sf : Squarefree n) (hs : 0 < s)
    (eq : area A B = n*s^2) : denominatorFloor n ≤ (duplicate (A,B)).2 := by
  have le := Nat.le_of_dvd hs (rootFactor_dvd sf eq)
  change denominatorFloor n ≤ denominator A B / (cancellation A B)^2
  apply (Nat.le_div_iff_mul_le (pow_pos (cancellation_pos _ _) _)).mpr
  rw [denominator, eq]
  calc
    _ = 4*n*(cancellation A B * rootFactor n)^2 := by unfold denominatorFloor; ring
    _ ≤ _ := by simpa [mul_assoc] using Nat.mul_le_mul_left (4*n) (Nat.pow_le_pow_left le 2)

/-- The first reduced numerator and denominator are strictly ordered integers.
Both enter the next numerator with a positive sign. -/
theorem second_numerator_floor {A B n s : ℕ} (co : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) (sf : Squarefree n) (hs : 0 < s) (eq : area A B = n*s^2) :
    (heightRadicand n)^2 ≤ (duplicate (duplicate (A,B))).1 := by
  let z := duplicate (A,B)
  obtain ⟨_, _, hlt, _, ev⟩ := duplicate_state co ha hb hne
  have hd : denominatorFloor n ≤ z.2 := first_denominator_floor sf hs eq
  have hn : denominatorFloor n + 1 ≤ z.1 := Nat.succ_le_of_lt (hd.trans_lt hlt)
  have no : ¬ (Odd z.1 ∧ Odd z.2) := fun h => (Nat.not_even_iff_odd.mpr h.2) ev
  change _ ≤ (duplicate z).1
  simp only [duplicate, cancellation, if_neg no, one_pow, Nat.div_one, numerator]
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left hn 2) (Nat.pow_le_pow_left hd 2)) 2

/-- H is the normalized log height of the duplication orbit, twice the
canonical height of a point with this orbit. -/
theorem height_lower_of_area {A B n s : ℕ} (co : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) (sf : Squarefree n) (hs : 0 < s) (eq : area A B = n*s^2) :
    ∃ H : ℝ, Tendsto (lowerLog A B) atTop (𝓝 H) ∧ Real.log (heightRadicand n : ℝ) / 8 ≤ H := by
  obtain ⟨H, lim, bounds⟩ := height_limit_intervals co ha hb hne
  refine ⟨H, lim, le_trans ?_ (bounds 1).1⟩
  have le := second_numerator_floor co ha hb hne sf hs eq
  have castLe : (heightRadicand n : ℝ)^2 ≤ ((duplicate (duplicate (A,B))).1 : ℝ) := by
    exact_mod_cast le
  have hp : (0:ℝ) < (heightRadicand n : ℝ) := by unfold heightRadicand; positivity
  have logLe := Real.log_le_log (pow_pos hp _) castLe
  rw [Real.log_pow] at logLe
  change _ ≤ Real.log ((duplicate (duplicate (A,B))).1 : ℝ) / ((4:ℝ)^(1+1))
  norm_num at logLe ⊢
  linarith

#print axioms first_denominator_floor
#print axioms second_numerator_floor
#print axioms height_lower_of_area
end AxisRankDuplication

