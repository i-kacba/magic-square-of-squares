import MagicSquareResearch.AxisRankDuplication

/-! Finite bounds for the iterates used in the normalized height limit. -/

namespace AxisRankDuplication

theorem duplicate_state {A B : ℕ} (co : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) :
    let z := duplicate (A,B)
    z.1.Coprime z.2 ∧ 0 < z.2 ∧ z.2 < z.1 ∧ Odd z.1 ∧ Even z.2 := by
  dsimp only
  have gp : 0 < (cancellation A B)^2 := pow_pos (cancellation_pos _ _) _
  have cop : (duplicate (A,B)).1.Coprime (duplicate (A,B)).2 := by
    change (numerator A B / (cancellation A B)^2).Coprime
      (denominator A B / (cancellation A B)^2)
    rw [← duplication_gcd co]
    exact Nat.coprime_div_gcd_div_gcd (by rwa [duplication_gcd co])
  have gap_pos : 0 < gap A B := by
    have ne : (A : ℤ)^2 ≠ (B : ℤ)^2 := by
      intro eq
      apply hne
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast eq)
    unfold gap
    exact Nat.pos_of_ne_zero (by simpa using sub_ne_zero.mpr ne)
  have dp : 0 < denominator A B := by
    unfold denominator area
    positivity
  have dp' : 0 < (duplicate (A,B)).2 := by
    change 0 < denominator A B / (cancellation A B)^2
    rw [← duplication_gcd co]
    exact Nat.div_gcd_pos_of_pos_right _ dp
  obtain ⟨od, ev⟩ := duplicate_parity co
  have le : (duplicate (A,B)).2 ≤ (duplicate (A,B)).1 :=
    Nat.div_le_div_right (denominator_le_numerator A B)
  have lt : (duplicate (A,B)).2 < (duplicate (A,B)).1 := by
    have od' := Nat.odd_iff.mp od
    have ev' := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp ev)
    omega
  exact ⟨cop, dp', lt, od, ev⟩

private theorem next_numerator_ge_fourth {A B : ℕ} (ev : Even B) :
    A^4 ≤ (duplicate (A,B)).1 := by
  have hb : ¬ Odd B := by
    intro h
    have e := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp ev)
    have o := Nat.odd_iff.mp h
    omega
  have h : ¬ (Odd A ∧ Odd B) := fun h => hb h.2
  simp only [duplicate, cancellation, if_neg h, one_pow, Nat.div_one, numerator]
  calc
    _ = (A^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2

private theorem next_sum_le_fourth {A B : ℕ} (h : B ≤ A) :
    (duplicate (A,B)).1 + (duplicate (A,B)).2 ≤ (A+B)^4 := by
  calc
    _ ≤ numerator A B + denominator A B :=
      Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    _ ≤ _ := numerator_add_denominator_le h

/-- Starting on the positive branch, the numerator-plus-denominator grows
at most by a fourth power at each stage. -/
theorem iterate_sum_upper {A B : ℕ} (co : A.Coprime B) (hb : 0 < B) (hlt : B < A)
    (j : ℕ) :
    let z := (duplicate^[j]) (A,B)
    z.1 + z.2 ≤ (A+B)^(4^j) := by
  induction j generalizing A B with
  | zero => simp
  | succ j ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    let z := duplicate (A,B)
    have state := duplicate_state co (hb.trans hlt) hb hlt.ne'
    change z.1.Coprime z.2 ∧ 0 < z.2 ∧ z.2 < z.1 ∧ Odd z.1 ∧ Even z.2 at state
    have sub := ih state.1 state.2.1 state.2.2.1
    change ((duplicate^[j]) z).1 + ((duplicate^[j]) z).2 ≤ (z.1+z.2)^(4^j) at sub
    rw [pow_succ' 4 j, pow_mul]
    exact sub.trans (Nat.pow_le_pow_left (next_sum_le_fourth hlt.le) _)

private theorem iterate_on_reduced {A B : ℕ} (co : A.Coprime B) (hb : 0 < B) (hlt : B < A)
    (ev : Even B) (j : ℕ) : A^(4^j) ≤ ((duplicate^[j]) (A,B)).1 := by
  induction j generalizing A B with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    let z := duplicate (A,B)
    have state := duplicate_state co (hb.trans hlt) hb hlt.ne'
    change z.1.Coprime z.2 ∧ 0 < z.2 ∧ z.2 < z.1 ∧ Odd z.1 ∧ Even z.2 at state
    have sub := ih state.1 state.2.1 state.2.2.1 state.2.2.2.2
    have next : A^4 ≤ z.1 := next_numerator_ge_fourth ev
    rw [pow_succ' 4 j, pow_mul]
    exact (Nat.pow_le_pow_left next _).trans sub

/-- From the first duplication on, no powers of two cancel, so the first
reduced numerator gives a lower bound for all later numerators. -/
theorem iterate_numerator_lower {A B : ℕ} (co : A.Coprime B) (ha : 0 < A)
    (hb : 0 < B) (hne : A ≠ B) (j : ℕ) :
    (duplicate (A,B)).1^(4^j) ≤ ((duplicate^[j+1]) (A,B)).1 := by
  rw [Function.iterate_succ_apply]
  obtain ⟨co', hb', hlt, _, ev⟩ := duplicate_state co ha hb hne
  exact iterate_on_reduced co' hb' hlt ev j

/-- The arithmetic bound leading to the lower bound on canonical height. -/
theorem iterate_kappa_lower {A B n s : ℕ} (co : A.Coprime B) (ha : 0 < A)
    (hb : 0 < B) (hne : A ≠ B) (sf : Squarefree n) (hs : 0 < s)
    (eq : area A B = n * s^2) (j : ℕ) :
    (kappa n * n)^(4^j) ≤ ((duplicate^[j+1]) (A,B)).1 := by
  have first : kappa n * n ≤ (duplicate (A,B)).1 := by
    change kappa n * n ≤ numerator A B / (cancellation A B)^2
    apply (Nat.le_div_iff_mul_le (pow_pos (cancellation_pos A B) 2)).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using numerator_lower sf hs eq
  exact (Nat.pow_le_pow_left first _).trans (iterate_numerator_lower co ha hb hne j)

#print axioms duplicate_state
#print axioms iterate_sum_upper
#print axioms iterate_numerator_lower
#print axioms iterate_kappa_lower

end AxisRankDuplication
