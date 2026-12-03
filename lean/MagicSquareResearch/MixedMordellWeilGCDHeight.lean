import MagicSquareResearch.MixedMordellWeilPolynomialHeight

/-! The extended Euclidean algorithm over the bounded-degree input charts. -/
namespace MagicSquareCenter.MixedMordellWeil.PolyHeightControlled

open Polynomial
noncomputable section

variable {A : Type*} {h : A → ℝ}

private theorem xgcdAux_control (nonneg : ∀ x, 0≤h x)
    {r s t r' s' t' : A → ℚ[X]}
    (R : PolyHeightControlled h r) (S : PolyHeightControlled h s) (T : PolyHeightControlled h t)
    (R' : PolyHeightControlled h r') (S' : PolyHeightControlled h s') (T' : PolyHeightControlled h t') :
    let E (x : A) := EuclideanDomain.xgcdAux (r x) (s x) (t x) (r' x) (s' x) (t' x)
    PolyHeightControlled h (fun x => (E x).1) ∧
      PolyHeightControlled h (fun x => (E x).2.1) ∧
      PolyHeightControlled h (fun x => (E x).2.2) := by
  obtain ⟨n,hn⟩ := R.1
  have B : ∀ x, (r x).degree < (↑(n+1) : WithBot ℕ) := by
    intro x
    exact (degree_le_natDegree.trans (Nat.cast_le.mpr (hn x))).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  generalize n+1=k at B
  clear hn n
  induction k generalizing r s t r' s' t' with
  | zero =>
    have H (x : A) : r x=0 := by
      by_contra C
      have E := B x
      rw [degree_eq_natDegree C] at E
      have absurd : (r x).natDegree<0 := Nat.cast_lt.mp E
      omega
    simpa only [H,EuclideanDomain.xgcd_zero_left] using And.intro R' (And.intro S' T')
  | succ k ih =>
    classical
    let condition (x : A) := r x≠0
    let mod (x : A) := if condition x then r' x % r x else 0
    let quot (x : A) := r' x / r x
    obtain ⟨D,M⟩ := divMod nonneg R' R
    have Mod : PolyHeightControlled h mod := ite nonneg condition M (const 0)
    have bound (x : A) : (mod x).degree < (↑k : WithBot ℕ) := by
      by_cases good : condition x
      · have d : (mod x).degree<(r x).degree := by
          simpa only [mod,if_pos good] using degree_mod_lt (r' x) good
        by_cases z : mod x=0
        · simp [z]
        · rw [degree_eq_natDegree z,degree_eq_natDegree good] at d
          have b := B x
          rw [degree_eq_natDegree good] at b
          rw [degree_eq_natDegree z]
          exact Nat.cast_lt.mpr (by have d' := Nat.cast_lt.mp d; have b' := Nat.cast_lt.mp b; omega)
      · simp [mod,good]
    let ss (x : A) := s' x-quot x*s x
    let tt (x : A) := t' x-quot x*t x
    have HS : PolyHeightControlled h ss := S'.sub (D.mul S)
    have HT : PolyHeightControlled h tt := T'.sub (D.mul T)
    obtain ⟨U,V,W⟩ := ih Mod HS HT R S T bound
    let E (x : A) := EuclideanDomain.xgcdAux (r x) (s x) (t x) (r' x) (s' x) (t' x)
    let E' (x : A) := EuclideanDomain.xgcdAux (mod x) (ss x) (tt x) (r x) (s x) (t x)
    have eq (x : A) : E x=if condition x then E' x else (r' x,s' x,t' x) := by
      by_cases good : condition x
      · simpa only [E,E',ss,tt,quot,mod,if_pos good] using EuclideanDomain.xgcdAux_rec good
      · have e : r x=0 := by simpa only [condition,ne_eq,not_not] using good
        simp only [E,if_neg good,e,EuclideanDomain.xgcd_zero_left]
    have eq₁ (x : A) : (E x).1=if condition x then (E' x).1 else r' x := by rw [eq]; split_ifs <;> rfl
    have eq₂ (x : A) : (E x).2.1=if condition x then (E' x).2.1 else s' x := by rw [eq]; split_ifs <;> rfl
    have eq₃ (x : A) : (E x).2.2=if condition x then (E' x).2.2 else t' x := by rw [eq]; split_ifs <;> rfl
    change PolyHeightControlled h (fun x => (E x).1) ∧
      PolyHeightControlled h (fun x => (E x).2.1) ∧ PolyHeightControlled h (fun x => (E x).2.2)
    exact ⟨by simpa only [eq₁] using ite nonneg condition U R',
      by simpa only [eq₂] using ite nonneg condition V S',
      by simpa only [eq₃] using ite nonneg condition W T'⟩

theorem extendedGCD (nonneg : ∀ x, 0≤h x) {p q : A → ℚ[X]}
    (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => EuclideanDomain.gcd (p x) (q x)) ∧
      PolyHeightControlled h (fun x => EuclideanDomain.gcdA (p x) (q x)) ∧
      PolyHeightControlled h (fun x => EuclideanDomain.gcdB (p x) (q x)) := by
  obtain ⟨D,U,V⟩ := xgcdAux_control nonneg P (const 1) (const 0) Q (const 0) (const 1)
  exact ⟨by simpa only [EuclideanDomain.xgcdAux_val] using D,
    by simpa only [EuclideanDomain.xgcdAux_val,EuclideanDomain.xgcd_val] using U,
    by simpa only [EuclideanDomain.xgcdAux_val,EuclideanDomain.xgcd_val] using V⟩

#print axioms extendedGCD

end
end MagicSquareCenter.MixedMordellWeil.PolyHeightControlled

