import MagicSquareResearch.MixedMordellWeilArithmeticHeight
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Bounded-degree rational polynomial operations preserve linear height bounds. -/
namespace MagicSquareCenter.MixedMordellWeil

open Polynomial
noncomputable section

def PolyHeightControlled {A : Type*} (h : A → ℝ) (p : A → ℚ[X]) : Prop :=
  (∃ n : ℕ, ∀ x, (p x).natDegree≤n) ∧
  ∀ i, HeightControlled h (fun x => (p x).coeff i)

namespace PolyHeightControlled

variable {A : Type*} {h : A → ℝ} {p q : A → ℚ[X]}

theorem const (a : ℚ[X]) : PolyHeightControlled h (fun _ => a) :=
  ⟨⟨a.natDegree,fun _ => le_rfl⟩,fun i => HeightControlled.const (a.coeff i)⟩

theorem C {f : A → ℚ} (F : HeightControlled h f) :
    PolyHeightControlled h (fun x => Polynomial.C (f x)) := by
  refine ⟨⟨0,fun _ => by simp⟩,fun i => ?_⟩
  by_cases hi : i=0
  · subst i
    simpa using F
  · simpa only [coeff_C,if_neg hi] using (HeightControlled.const (h:=h) 0)

theorem add (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => p x+q x) := by
  obtain ⟨⟨m,hm⟩,P⟩ := P
  obtain ⟨⟨n,hn⟩,Q⟩ := Q
  exact ⟨⟨max m n,fun x => (natDegree_add_le _ _).trans (max_le_max (hm x) (hn x))⟩,
    fun i => by simpa only [coeff_add] using (P i).add (Q i)⟩

theorem neg (P : PolyHeightControlled h p) : PolyHeightControlled h (fun x => -p x) :=
  ⟨by simpa only [natDegree_neg] using P.1,fun i => by simpa only [coeff_neg] using (P.2 i).neg⟩

theorem sub (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => p x-q x) := by simpa only [sub_eq_add_neg] using P.add Q.neg

theorem mul (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => p x*q x) := by
  obtain ⟨⟨m,hm⟩,P⟩ := P
  obtain ⟨⟨n,hn⟩,Q⟩ := Q
  refine ⟨⟨m+n,fun x => natDegree_mul_le.trans (add_le_add (hm x) (hn x))⟩,fun i => ?_⟩
  simp only [coeff_mul]
  exact HeightControlled.sum _ _ (fun j _ => (P j.1).mul (Q j.2))

theorem ite (nonneg : ∀ x, 0≤h x) (c : A → Prop) [DecidablePred c]
    (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => if c x then p x else q x) := by
  obtain ⟨⟨m,hm⟩,P⟩ := P
  obtain ⟨⟨n,hn⟩,Q⟩ := Q
  refine ⟨⟨max m n,fun x => ?_⟩,fun i => ?_⟩
  · change (if c x then p x else q x).natDegree ≤ max m n
    split_ifs with hc
    · exact (hm x).trans (le_max_left _ _)
    · exact (hn x).trans (le_max_right _ _)
  · have eq (x : A) :
        (if c x then p x else q x).coeff i=if c x then (p x).coeff i else (q x).coeff i := by
      split_ifs <;> rfl
    simpa only [eq] using HeightControlled.ite nonneg c (P i) (Q i)

theorem X_pow (nonneg : ∀ x, 0≤h x) (e : A → ℕ) {n : ℕ} (H : ∀ x, e x≤n) :
    PolyHeightControlled h (fun x => X^(e x)) := by
  refine ⟨⟨n,fun x => by simpa only [natDegree_X_pow] using H x⟩,fun i => ?_⟩
  simp only [coeff_X_pow]
  exact HeightControlled.ite nonneg _ (HeightControlled.const 1) (HeightControlled.const 0)

theorem leadingCoeff (nonneg : ∀ x, 0≤h x) (P : PolyHeightControlled h p) :
    HeightControlled h (fun x => (p x).leadingCoeff) := by
  obtain ⟨⟨m,hm⟩,P⟩ := P
  have E (x : A) :
      (p x).leadingCoeff=∑ i∈Finset.range (m+1),
        if i=(p x).natDegree then (p x).coeff i else 0 := by
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm x)))]
    rfl
  simp only [E]
  exact HeightControlled.sum _ _ (fun i _ =>
    HeightControlled.ite nonneg _ (P i) (HeightControlled.const 0))

private theorem monic_step (p q : ℚ[X]) (M : q.Monic) (cond : q.degree≤p.degree ∧ p≠0) :
    let z := Polynomial.C p.leadingCoeff*X^(p.natDegree-q.natDegree)
    p /ₘ q = z+(p-q*z)/ₘ q ∧ p %ₘ q=(p-q*z)%ₘ q := by
  dsimp only
  constructor
  · conv_lhs => unfold divByMonic
    rw [dif_pos M,divModByMonicAux,dif_pos cond]
    rw [divByMonic,dif_pos M]
  · conv_lhs => unfold modByMonic
    rw [dif_pos M,divModByMonicAux,dif_pos cond]
    rw [modByMonic,dif_pos M]

private theorem monic_stop (p q : ℚ[X])
    (cond : ¬ (q.Monic ∧ q.degree≤p.degree ∧ p≠0)) :
    p /ₘ q=0 ∧ p %ₘ q=p := by
  by_cases M : q.Monic
  · have fail : ¬ (q.degree≤p.degree ∧ p≠0) := fun H => cond ⟨M,H⟩
    constructor
    · rw [divByMonic,dif_pos M,divModByMonicAux,dif_neg fail]
    · rw [modByMonic,dif_pos M,divModByMonicAux,dif_neg fail]
  · exact ⟨divByMonic_eq_of_not_monic _ M,modByMonic_eq_of_not_monic _ M⟩

/-- Long division recurses at most as many times as the input degree bound.
At each step the two new coefficients are rational expressions in controlled data. -/
theorem divModByMonic (nonneg : ∀ x, 0≤h x)
    (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => p x /ₘ q x) ∧
      PolyHeightControlled h (fun x => p x %ₘ q x) := by
  obtain ⟨n,hn⟩ := P.1
  have B : ∀ x, (p x).degree < (↑(n+1) : WithBot ℕ) := by
    intro x
    exact (degree_le_natDegree.trans (Nat.cast_le.mpr (hn x))).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  generalize n+1=k at B
  clear hn n
  induction k generalizing p with
  | zero =>
    have H (x : A) : p x=0 := by
      by_contra hp
      have E := B x
      rw [degree_eq_natDegree hp] at E
      have F : (p x).natDegree<0 := Nat.cast_lt.mp E
      omega
    simpa only [H,zero_divByMonic,zero_modByMonic] using
      And.intro (const (h:=h) (0:ℚ[X])) (const (h:=h) (0:ℚ[X]))
  | succ k ih =>
    classical
    let condition (x : A) := (q x).Monic ∧ (q x).degree≤(p x).degree ∧ p x≠0
    let power (x : A) := (p x).natDegree-(q x).natDegree
    let z (x : A) := Polynomial.C (p x).leadingCoeff*X^(power x)
    let r (x : A) := if condition x then p x-q x*z x else 0
    obtain ⟨m,hm⟩ := P.1
    have Z : PolyHeightControlled h z := (C (leadingCoeff nonneg P)).mul
      (X_pow nonneg power (fun x => (Nat.sub_le ..).trans (hm x)))
    have R : PolyHeightControlled h r := ite nonneg condition (P.sub (Q.mul Z)) (const 0)
    have bound (x : A) : (r x).degree < (↑k : WithBot ℕ) := by
      by_cases good : condition x
      · have d : (r x).degree<(p x).degree := by
          simpa only [r,if_pos good,z,power] using div_wf_lemma good.2 good.1
        by_cases rz : r x=0
        · simp [rz]
        · rw [degree_eq_natDegree rz,degree_eq_natDegree good.2.2] at d
          have b := B x
          rw [degree_eq_natDegree good.2.2] at b
          rw [degree_eq_natDegree rz]
          exact Nat.cast_lt.mpr (by have d' := Nat.cast_lt.mp d; have b' := Nat.cast_lt.mp b; omega)
      · simp [r,good]
    obtain ⟨D,M⟩ := ih R bound
    have E₁ (x : A) : p x /ₘ q x =
        if condition x then z x+r x /ₘ q x else 0 := by
      by_cases good : condition x
      · simpa only [z,power,r,if_pos good] using (monic_step (p x) (q x) good.1 good.2).1
      · simpa only [if_neg good] using (monic_stop (p x) (q x) good).1
    have E₂ (x : A) : p x %ₘ q x =
        if condition x then r x %ₘ q x else p x := by
      by_cases good : condition x
      · simpa only [r,if_pos good] using (monic_step (p x) (q x) good.1 good.2).2
      · simpa only [if_neg good] using (monic_stop (p x) (q x) good).2
    exact ⟨by simpa only [E₁] using ite nonneg condition (Z.add D) (const 0),
      by simpa only [E₂] using ite nonneg condition M P⟩

theorem divMod (nonneg : ∀ x, 0≤h x)
    (P : PolyHeightControlled h p) (Q : PolyHeightControlled h q) :
    PolyHeightControlled h (fun x => p x / q x) ∧
      PolyHeightControlled h (fun x => p x % q x) := by
  have Cinv := C (leadingCoeff nonneg Q).inv
  obtain ⟨D,M⟩ := divModByMonic nonneg P (Q.mul Cinv)
  exact ⟨by simpa only [div_def] using Cinv.mul D,by simpa only [mod_def] using M⟩

end PolyHeightControlled

#print axioms PolyHeightControlled.divModByMonic
#print axioms PolyHeightControlled.divMod

end
end MagicSquareCenter.MixedMordellWeil

