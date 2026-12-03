import MagicSquareResearch.AxisRankDuplicationIteration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-! Certified intervals for the normalized logarithmic height of a duplication orbit. -/
namespace AxisRankDuplication

open Filter Set
open scoped Topology

private theorem orbit_state {A B : ℕ} (co : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) (j : ℕ) :
    let z := (duplicate^[j+1]) (A,B)
    z.1.Coprime z.2 ∧ 0 < z.2 ∧ z.2 < z.1 ∧ Odd z.1 ∧ Even z.2 := by
  induction j with
  | zero => simpa using duplicate_state co ha hb hne
  | succ j ih =>
    obtain ⟨hco, hp, hlt, _, _⟩ := ih
    rw [Function.iterate_succ_apply']
    exact duplicate_state hco (hp.trans hlt) hp hlt.ne'

/-- The factor 4^(j+1) accounts for the first duplication, which may cancel. -/
noncomputable def lowerLog (A B j : ℕ) : ℝ :=
  Real.log (((duplicate^[j+1]) (A,B)).1 : ℝ) / (4:ℝ)^(j+1)

noncomputable def upperLog (A B j : ℕ) : ℝ :=
  let z := (duplicate^[j+1]) (A,B)
  Real.log ((z.1 + z.2 : ℕ) : ℝ) / (4:ℝ)^(j+1)

private theorem compare_logs {A B u v : ℕ} (hu : 0 < A) (h : A^(4^u) ≤ B) :
    Real.log (A : ℝ) / (4:ℝ)^v ≤ Real.log (B : ℝ) / (4:ℝ)^(v+u) := by
  have hh : (A:ℝ)^(4^u) ≤ (B:ℝ) := by exact_mod_cast h
  have hh' := Real.log_le_log (pow_pos (by exact_mod_cast hu) _) hh
  rw [Real.log_pow] at hh'
  push_cast at hh'
  rw [pow_add, ← div_div]
  apply (le_div_iff₀ (by positivity)).2
  rw [div_mul_eq_mul_div, mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right hh' (by positivity)

private theorem compare_upper {A B u v : ℕ} (ha : 0 < A) (h : A ≤ B^(4^u)) :
    Real.log (A : ℝ) / (4:ℝ)^(v+u) ≤ Real.log (B : ℝ) / (4:ℝ)^v := by
  have hh : (A:ℝ) ≤ (B:ℝ)^(4^u) := by exact_mod_cast h
  have hh' := Real.log_le_log (by exact_mod_cast ha) hh
  rw [Real.log_pow] at hh'
  push_cast at hh'
  rw [pow_add, ← div_div]
  apply (div_le_iff₀ (by positivity)).2
  rw [div_mul_eq_mul_div, mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right hh' (by positivity)

/-- The interval computed at any positive iterate contains the limit. -/
theorem height_limit_intervals {A B : ℕ} (co : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) :
    ∃ H : ℝ, Tendsto (lowerLog A B) atTop (𝓝 H) ∧
      ∀ j, lowerLog A B j ≤ H ∧ H ≤ upperLog A B j ∧
        upperLog A B j - lowerLog A B j < Real.log 2 / (4:ℝ)^(j+1) := by
  have mono : Monotone (lowerLog A B) := by
    apply monotone_nat_of_le_succ
    intro j
    obtain ⟨hc, hp, hlt, _, ev⟩ := orbit_state co ha hb hne j
    let z := (duplicate^[j+1]) (A,B)
    have hdup : z.1^4 ≤ (duplicate z).1 := by
      have ne : ¬ (Odd z.1 ∧ Odd z.2) := fun h => (Nat.not_even_iff_odd.mpr h.2) ev
      simp only [duplicate, cancellation, if_neg ne, one_pow, Nat.div_one, numerator]
      calc _ = (z.1^2)^2 := by ring
           _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
    unfold lowerLog
    rw [Function.iterate_succ_apply' (n := j+1)]
    exact compare_logs (u := 1) (v := j+1) (hp.trans hlt) (by simpa only [pow_one] using hdup)
  have tail_bound (j k : ℕ) : lowerLog A B (j+k) ≤ upperLog A B j := by
    let z := (duplicate^[j+1]) (A,B)
    obtain ⟨hc, hp, hlt, _, _⟩ := orbit_state co ha hb hne j
    have hu := iterate_sum_upper hc hp hlt k
    have hz : (duplicate^[k]) z = (duplicate^[j+k+1]) (A,B) := by
      rw [show j+k+1 = k+(j+1) by omega, Function.iterate_add_apply]
    change ((duplicate^[k]) z).1 + ((duplicate^[k]) z).2 ≤ (z.1+z.2)^(4^k) at hu
    rw [hz] at hu
    have pos := orbit_state co ha hb hne (j+k)
    unfold lowerLog upperLog
    dsimp only
    rw [show j+k+1 = j+1+k by omega] at *
    exact compare_upper (u := k) (v := j+1) (pos.2.1.trans pos.2.2.1)
      ((Nat.le_add_right _ _).trans hu)
  have upper (j i : ℕ) := (mono (Nat.le_add_left i j)).trans (tail_bound j i)
  have bu : BddAbove (range (lowerLog A B)) := ⟨_, forall_mem_range.mpr (upper 0)⟩
  refine ⟨_, tendsto_atTop_ciSup mono bu, fun j =>
    ⟨le_ciSup bu j, ciSup_le (upper j), ?_⟩⟩
  let z := (duplicate^[j+1]) (A,B)
  obtain ⟨_, hp, hlt, _, _⟩ := orbit_state co ha hb hne j
  change Real.log ((z.1+z.2:ℕ):ℝ) / _ - Real.log (z.1:ℝ) / _ < _
  rw [← sub_div]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hpos : (0:ℝ) < z.1 := by exact_mod_cast hp.trans hlt
  rw [sub_lt_iff_lt_add, ← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne']
  apply Real.log_lt_log (by positivity)
  push_cast
  have hh : (z.2:ℝ) < z.1 := by exact_mod_cast hlt
  linarith

#print axioms height_limit_intervals
end AxisRankDuplication
