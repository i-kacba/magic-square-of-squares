import MagicSquareResearch.SquareOrthant
import Mathlib.Data.Nat.Squarefree

/-! The squarefree (1,1,1,2) profile forces nonnegative row/column orientation. -/
namespace SquareOrthant

open MagicSquareCenter
open MagicSquareCenter.GaussianWords (weight row_extremal)
open MagicSquareCenter.PhaseRelations (columnWords)
open ThreePrimeResidual GlobalQuartet
open scoped BigOperators

private def digit (v : Fin 3) : ℚ := (v.val:ℚ)-1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ternary_table :
    ∀ (u : Fin 4 → Fin 3) (heavy omitted : Fin 4),
      (∀ j, j ≠ omitted → digit (u j) ≠ 0) →
      (∑ j, (if j=heavy then 2 else 1:ℚ)*digit (u j))=0 →
      ∃ o : Fin 4, o ≠ heavy ∧ digit (u o)=0 ∧
        (digit (u heavy)= -1 ∨ digit (u heavy)=1) ∧
        ∀ j, j≠heavy → j≠o → digit (u j)= -digit (u heavy) := by
  decide +kernel

/-- After aligning the input by coefficient signs, precisely one light
coordinate vanishes. The two remaining light entries oppose the heavy entry. -/
theorem row_pattern (u : Fin 4 → ℚ) (heavy : Fin 4)
    (ternary : ∀ j, u j = -1 ∨ u j=0 ∨ u j=1)
    (supported : ∃ o : Fin 4, ∀ j, j≠o → u j≠0)
    (dot : (∑ j, (if j=heavy then 2 else 1:ℚ)*u j)=0) :
    ∃ o : Fin 4, o ≠ heavy ∧ u o=0 ∧ (u heavy= -1 ∨ u heavy=1) ∧
      ∀ j, j≠heavy → j≠o → u j= -u heavy := by
  have E (j : Fin 4) : ∃ v : Fin 3, digit v = u j := by
    rcases ternary j with h|h|h
    · exact ⟨0,by rw [h]; norm_num [digit]⟩
    · exact ⟨1,by rw [h]; norm_num [digit]⟩
    · exact ⟨2,by rw [h]; norm_num [digit]⟩
  choose v eq using E
  obtain ⟨o,reg⟩ := supported
  have H := ternary_table v heavy o (by simpa only [eq] using reg)
    (by simpa only [eq] using dot)
  simpa only [eq] using H

/-- Every ternary row family of this profile can be signed into one orthant. -/
theorem coherent_of_profile_1112 {ι : Type*} (R : ι → Fin 4 → ℚ) (heavy : Fin 4)
    (ternary : ∀ i j, R i j= -1 ∨ R i j=0 ∨ R i j=1)
    (regular : ∀ i, ∃ o : Fin 4, ∀ j, j≠o → |R i j|=1)
    (s : Fin 4 → Bool)
    (dot : ∀ i, (∑ j, ((if j=heavy then 2 else 1):ℚ)*(signInt (s j):ℚ)*R i j)=0) :
    Coherent R := by
  let u (i : ι) (j : Fin 4) := (signInt (s j):ℚ)*R i j
  have pattern (i : ι) := row_pattern (u i) heavy (by
    intro j
    rcases ternary i j with H|H|H <;> cases b : s j <;> norm_num [u,b,signInt,H]) (by
    obtain ⟨o,reg⟩ := regular i
    refine ⟨o,fun j ne => mul_ne_zero ?_ ?_⟩
    · cases b : s j <;> norm_num [b,signInt]
    · intro Z
      have H := reg j ne
      simp [Z] at H) (by simpa only [u,mul_assoc] using dot i)
  let r (i : ι) : Bool := decide (u i heavy < 0)
  let c (j : Fin 4) : Bool := if j=heavy then !(s j) else s j
  refine ⟨r,c,fun i j => ?_⟩
  obtain ⟨o, different, zero, mode, light⟩ := pattern i
  have orient : (signInt (c j):ℚ)*R i j = if j=heavy then -u i j else u i j := by
    by_cases h : j=heavy
    · subst j
      cases b : s heavy <;> simp [c,b,signInt,u]
    · simp [c,h,u]
  have entry : (if j=heavy then -u i j else u i j)=0 ∨
      (if j=heavy then -u i j else u i j)= -u i heavy := by
    by_cases h : j=heavy
    · subst j
      exact Or.inr (by simp)
    · by_cases e : j=o
      · subst j
        exact Or.inl (by simp [different,zero])
      · exact Or.inr (by simpa [h] using light j h e)
  rw [mul_assoc, orient]
  rcases entry with E|E
  · simp [E]
  · rw [E]
    rcases mode with H|H <;> norm_num [r,H,signInt]

/-- Every placement of the coefficient of magnitude two and every choice
of signs in the (1,1,1,2) profile are excluded from the squarefree kernel. -/
theorem physical_profile_1112_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (squarefree : Squarefree e)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy : Fin 4) (n : Fin 4 → ℤ)
    (mag : ∀ j, |n j| = if j=heavy then 2 else 1) :
    (fun j => (n j:ℚ)) ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro mem
  let R (i : e.primeFactors) (j : Fin 4) := weight (e.factorization i) (idx i j)
  let s (j : Fin 4) : Bool := decide (0 ≤ n j)
  have decomposition (j : Fin 4) :
      (n j:ℚ) = ((if j=heavy then 2 else 1):ℚ)*(signInt (s j):ℚ) := by
    have H := mag j
    have intEq : n j = ((if j=heavy then 2 else 1):ℤ)*signInt (s j) := by
      by_cases pos : 0≤n j
      · simpa [s,pos,signInt,abs_of_nonneg pos] using H
      · rw [abs_of_nonpos (le_of_not_ge pos)] at H
        simp [s,pos,signInt]
        omega
    by_cases h : j=heavy
    · simp only [h, if_pos] at intEq ⊢
      exact_mod_cast intEq
    · simp only [if_neg h] at intEq ⊢
      exact_mod_cast intEq
  have ternary (i : e.primeFactors) (j : Fin 4) : R i j= -1 ∨ R i j=0 ∨ R i j=1 := by
    obtain ⟨p,d,_⟩ := Nat.mem_primeFactors.mp i.property
    have k : e.factorization i=1 := Nat.factorization_eq_one_of_squarefree squarefree p d
    have small : idx i j ≤ 2 := by simpa [k] using bound i j
    have I : idx i j=0 ∨ idx i j=1 ∨ idx i j=2 := by omega
    rcases I with H|H|H <;> norm_num [R,k,H,weight]
  have regular (i : e.primeFactors) : ∃ o : Fin 4, ∀ j, j≠o → |R i j|=1 :=
    (row_extremal he prim sq π idx norm bound fit i).2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at mem
  have dot (i : e.primeFactors) :
      (∑ j, ((if j=heavy then 2 else 1):ℚ)*(signInt (s j):ℚ)*R i j)=0 := by
    have H := congrFun mem i
    change (∑ j, R i j*(n j:ℚ))=0 at H
    rw [←H]
    apply Finset.sum_congr rfl
    intro j _
    rw [decomposition j]
    ring
  exact physical_not_coherent he prim distinct sq π idx norm bound fit
    (coherent_of_profile_1112 R heavy ternary regular s dot)

#print axioms row_pattern
#print axioms coherent_of_profile_1112
#print axioms physical_profile_1112_not_in_kernel

end SquareOrthant
