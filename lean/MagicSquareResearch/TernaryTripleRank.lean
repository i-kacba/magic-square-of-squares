import MagicSquareResearch.SquarefreeThreeCoefficients
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Localization.Integer

/-! Independence of three ternary columns from the two possible signed relations. -/
namespace MagicSquareCenter.GaussianWords
open GlobalQuartet

private theorem abs_signed_coefficient (v : ℤ) :
    |v| * signInt (decide (0≤v))=v := by
  by_cases h : 0≤v
  · simp [signInt,h,abs_of_nonneg h]
  · simp [signInt,h,abs_of_neg (lt_of_not_ge h)]

theorem ternary_triple_independent {ι : Type*} (R : ι → Fin 3 → ℤ)
    (bounds : ∀ i j, |R i j|≤1) (active : ∀ j, ∃ i, R i j≠0)
    (separate : ∀ j l : Fin 3, j≠l →
      ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l))
    (units : ∀ s : Fin 3 → Bool, ¬∀ i, (∑ j, signInt (s j)*R i j)=0)
    (twice : ∀ (s : Fin 3 → Bool) (d : Fin 3), ¬∀ i,
      (∑ j, (signInt (s j)*(if d=j then 2 else 1))*R i j)=0) :
    LinearIndependent ℚ (fun j i => (R i j:ℚ)) := by
  classical
  have intfree (c : Fin 3 → ℤ) (rel : ∀ i, (∑ j, c j*R i j)=0) : ∀ j, c j=0 := by
    let s (j : Fin 3) : Bool := decide (0≤c j)
    let w (j : Fin 3) := |c j|
    let p := Tuple.sort w
    let V (j : Fin 3) (i : ι) := signInt (s j)*R i j
    have mag (i j) : |V j i|≤1 := by cases H : s j <;> simpa [V,signInt,H] using bounds i j
    have non (j) : ∃ i, V j i≠0 := by
      obtain ⟨i,H⟩ := active j
      exact ⟨i,by cases K : s j <;> simpa [V,signInt,K] using H⟩
    have sep (j l : Fin 3) (jl : j≠l) : ¬((∀ i, V j i=V l i) ∨ ∀ i, V j i= -V l i) := by
      intro bad
      apply separate j l jl
      rcases bad with E|E <;> cases H : s j <;> cases J : s l
      all_goals first
        | left; intro i; have := E i; simp [V,signInt,H,J] at this; omega
        | right; intro i; have := E i; simp [V,signInt,H,J] at this; omega
    have total (i) : (∑ j, w j*V j i)=0 := by
      simpa only [V,←mul_assoc,w,s,abs_signed_coefficient] using rel i
    have sorted (i) : w (p 0)*V (p 0) i+w (p 1)*V (p 1) i+w (p 2)*V (p 2) i=0 := by
      simpa only [Fin.sum_univ_three] using
        (Equiv.sum_comp p (fun j => w j*V j i)).trans (total i)
    have xy : w (p 0)≤w (p 1) := Tuple.monotone_sort w (by decide : (0:Fin 3)≤1)
    have yz : w (p 1)≤w (p 2) := Tuple.monotone_sort w (by decide : (1:Fin 3)≤2)
    have x0 : 0≤w (p 0) := abs_nonneg _
    by_cases zero : w (p 0)=0
    · have eq : w (p 1)=w (p 2) := by
        obtain ⟨i,ni⟩ := non (p 2)
        have E := sorted i
        rw [zero,zero_mul,zero_add] at E
        have HB := abs_le.mp (mag i (p 1))
        have HC := abs_le.mp (mag i (p 2))
        generalize V (p 1) i=B at *
        generalize V (p 2) i=C at *
        obtain ⟨_,_⟩ := HB
        obtain ⟨_,_⟩ := HC
        interval_cases B <;> interval_cases C <;> simp_all <;> omega
      have z2 : w (p 2)=0 := by
        by_contra ne
        apply sep (p 1) (p 2) (p.injective.ne (by decide : (1:Fin 3)≠2))
        right
        intro i
        have E := sorted i
        rw [zero,zero_mul,zero_add,eq,←mul_add] at E
        have := (mul_eq_zero.mp E).resolve_left ne
        omega
      intro j
      obtain ⟨l,rfl⟩ := p.surjective j
      have W : w (p l)=0 := by fin_cases l <;> first | exact zero | exact eq.trans z2 | exact z2
      exact abs_eq_zero.mp W
    · have xp : 0<w (p 0) := lt_of_le_of_ne x0 (Ne.symm zero)
      obtain ⟨eq,next⟩ := three_ternary_coefficients (V (p 0)) (V (p 1)) (V (p 2))
        (fun i => ⟨mag i _,mag i _,mag i _⟩) (non _) (non _)
        (fun h => sep _ _ (p.injective.ne (by decide : (0:Fin 3)≠1)) (Or.inl h))
        xp xy yz sorted
      exfalso
      rcases next with z|z
      · have W (j) : w j=w (p 0) := by
          obtain ⟨l,rfl⟩ := p.surjective j
          fin_cases l <;> first | rfl | exact eq.symm | exact z
        apply units s
        intro i
        apply mul_left_cancel₀ zero
        rw [mul_zero,Finset.mul_sum,←total i]
        exact Finset.sum_congr rfl (fun j _ => congrArg (· * V j i) (W j).symm)
      · have W (j) : w j=w (p 0)*(if p 2=j then 2 else 1) := by
          obtain ⟨l,rfl⟩ := p.surjective j
          fin_cases l <;> simp [eq,z,mul_comm]
        apply twice s (p 2)
        intro i
        apply mul_left_cancel₀ zero
        rw [mul_zero,Finset.mul_sum,←total i]
        apply Finset.sum_congr rfl
        intro j _
        conv_rhs => rw [W j]
        dsimp only [V]
        ring
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  obtain ⟨d,D⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose n N using D
  have dn : ((d:ℤ):ℚ)≠0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have E (l) : (n l:ℚ)=(d:ℤ)*c l := by
    calc (n l:ℚ) = (d:ℤ) • c l := N l
         _ = _ := by simp [zsmul_eq_mul]
  have Z (i) : ∑ l, n l*R i l=0 := by
    have H := congrFun hc i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
    exact_mod_cast (show (∑ l, (n l:ℚ)*(R i l:ℚ))=0 by
      simp only [E,mul_assoc,←Finset.mul_sum,H,mul_zero])
  have val := E j
  rw [intfree n Z j,Int.cast_zero] at val
  exact (mul_eq_zero.mp val.symm).resolve_left dn

#print axioms ternary_triple_independent
end MagicSquareCenter.GaussianWords
