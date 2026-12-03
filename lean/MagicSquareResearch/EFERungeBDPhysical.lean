import MagicSquareResearch.EFERungeBDLaurent
import MagicSquareResearch.EFERungeForms

namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

def convertedTerm (side : Chart) (m : Term) : ℤ × ℕ × ℕ × ℕ :=
  match side with
  | .xPositive => (m.2.2, m.1.toNat, m.2.1.toNat, (-m.2.1).toNat)
  | .xNegative => (m.2.2, (-m.1).toNat, m.2.1.toNat, (-m.2.1).toNat)
  | .yPositive => (m.2.2, m.2.1.toNat, m.1.toNat, (-m.1).toNat)
  | .yNegative => (m.2.2, (-m.2.1).toNat, m.1.toNat, (-m.1).toNat)

def convert (side : Chart) (P : Terms) : EFERunge.Form := P.map (convertedTerm side)

noncomputable def chartEval (side : Chart) (P : EFERunge.Form) (x y : K) : K :=
  match side with
  | .xPositive => EFERunge.evaluate P x y y⁻¹
  | .xNegative => EFERunge.evaluate P x⁻¹ y y⁻¹
  | .yPositive => EFERunge.evaluate P y x x⁻¹
  | .yNegative => EFERunge.evaluate P y⁻¹ x x⁻¹

private theorem zpow_pos (x : K) {n : ℤ} (h : 0 ≤ n) : x ^ n = x ^ n.toNat := by
  conv_lhs => rw [← Int.toNat_of_nonneg h]
  exact zpow_natCast x _

private theorem zpow_neg_toNat (x : K) {n : ℤ} (h : n ≤ 0) : x ^ n = x⁻¹ ^ (-n).toNat := by
  rw [inv_pow, ← zpow_pos x (show 0 ≤ -n by omega), ← zpow_neg, neg_neg]

private theorem zpow_split (x : K) (n : ℤ) : x ^ n = x ^ n.toNat * x⁻¹ ^ (-n).toNat := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, inv_pow]

theorem convert_eval (side : Chart) (x y : K) (P : Terms)
    (s : ∀ m ∈ P, allowed side m) : eval x y P = chartEval side (convert side P) x y := by
  induction P with
  | nil => cases side <;> rfl
  | cons m ms ih =>
      have hm := s m (by simp)
      have mt := ih (fun n hn => s n (by simp [hn]))
      rw [eval_cons, mt]
      cases side
      · change termEval x y m + _ = (m.2.2 : K)*x^m.1.toNat*y^m.2.1.toNat*y⁻¹^(-m.2.1).toNat + chartEval .xPositive (convert .xPositive ms) x y
        rw [termEval, zpow_pos x hm, zpow_split y]
        ring
      · change termEval x y m + _ = (m.2.2 : K)*x⁻¹^(-m.1).toNat*y^m.2.1.toNat*y⁻¹^(-m.2.1).toNat + chartEval .xNegative (convert .xNegative ms) x y
        rw [termEval, zpow_neg_toNat x hm, zpow_split y]
        ring
      · change termEval x y m + _ = (m.2.2 : K)*y^m.2.1.toNat*x^m.1.toNat*x⁻¹^(-m.1).toNat + chartEval .yPositive (convert .yPositive ms) x y
        rw [termEval, zpow_pos y hm, zpow_split x]
        ring
      · change termEval x y m + _ = (m.2.2 : K)*y⁻¹^(-m.2.1).toNat*x^m.1.toNat*x⁻¹^(-m.1).toNat + chartEval .yNegative (convert .yNegative ms) x y
        rw [termEval, zpow_neg_toNat y hm, zpow_split x]
        ring

private theorem phase_norm {a : G} (ha : a ≠ 0) : ‖EFERunge.intoComplex (phase a)‖ = 1 := by
  have nz : ‖(a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using ha)
  have e (z : G) : EFERunge.intoComplex (emb z) = (z : ℂ) := IsFractionRing.lift_algebraMap ..
  simp only [phase,map_div₀,map_pow,e,norm_div,norm_pow,GaussianInt.toComplex_star,
    Complex.norm_conj,div_self (pow_ne_zero 2 nz)]

private theorem bound {x y : K} (hx : ‖EFERunge.intoComplex x‖ = 1)
    (hy : ‖EFERunge.intoComplex y‖ = 1) (P : Terms) :
    ‖EFERunge.intoComplex (eval x y P)‖ ≤ (mass P : ℝ) := by
  induction P with
  | nil => simp [mass]
  | cons m ms ih =>
      have he : ‖EFERunge.intoComplex (termEval x y m)‖ = (m.2.2.natAbs : ℝ) := by
        simp [termEval, map_zpow₀, hx, hy, Complex.norm_intCast]
      rw [eval_cons,map_add, show mass (m :: ms) = m.2.2.natAbs + mass ms by rfl, Nat.cast_add]
      exact (norm_add_le ..).trans (add_le_add he.le ih)

/-- Four integral, one-sided Laurent presentations give a bounded Gaussian value
at any two physical phases of distinct odd prime norms. -/
theorem bounded_of_presentations {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (po : p % 2 = 1) (ro : r % 2 = 1) {a c : G} (na : normZ a = p) (nc : normZ c = r)
    (h0 : Terms) (P : Chart → Terms) (support : ∀ j m, m ∈ P j → allowed j m)
    (ev : ∀ j, eval (phase a) (phase c) (P j) = eval (phase a) (phase c) h0) :
    ∃ z : G, eval (phase a) (phase c) h0 = emb z ∧ ‖(z : ℂ)‖ ≤ (mass h0 : ℝ) := by
  have E (j : Chart) : eval (phase a) (phase c) h0 =
      chartEval j (convert j (P j)) (phase a) (phase c) :=
    (ev j).symm.trans (convert_eval j _ _ _ (support j))
  obtain ⟨z, Z, _⟩ := EFERunge.bounded_physical_value hp hr pr po ro na nc
    _ _ _ _ (E .xPositive) (E .xNegative) (E .yPositive) (E .yNegative)
  have B := bound (phase_norm (generator_ne hp na)) (phase_norm (generator_ne hr nc)) h0
  rw [Z] at B
  have e : EFERunge.intoComplex (emb z) = (z : ℂ) := IsFractionRing.lift_algebraMap ..
  rw [e] at B
  exact ⟨z,Z,B⟩

theorem bounded_of_composite_presentations {a c : G} (A : EFEComposite.Primitive a) (C : EFEComposite.Primitive c)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (ag : 1<normZ a) (cg : 1<normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs)
    (h0 : Terms) (P : Chart → Terms) (support : ∀ j m, m ∈ P j → allowed j m)
    (ev : ∀ j, eval (phase a) (phase c) (P j) = eval (phase a) (phase c) h0) :
    ∃ z : G, eval (phase a) (phase c) h0 = emb z ∧ ‖(z : ℂ)‖ ≤ (mass h0 : ℝ) := by
  have E (j : Chart) : eval (phase a) (phase c) h0 =
      chartEval j (convert j (P j)) (phase a) (phase c) :=
    (ev j).symm.trans (convert_eval j _ _ _ (support j))
  obtain ⟨z, Z, _⟩ := EFERunge.bounded_composite_value A C ao co ag cg cop
    _ _ _ _ (E .xPositive) (E .xNegative) (E .yPositive) (E .yNegative)
  have B := bound (phase_norm (EFEComposite.nonzero_of_norm_gt ag)) (phase_norm (EFEComposite.nonzero_of_norm_gt cg)) h0
  rw [Z] at B
  have e : EFERunge.intoComplex (emb z) = (z : ℂ) := IsFractionRing.lift_algebraMap ..
  rw [e] at B
  exact ⟨z,Z,B⟩

#print axioms bounded_of_composite_presentations
#print axioms bounded_of_presentations

end ThreePrimeResidual.EFERungeBD
