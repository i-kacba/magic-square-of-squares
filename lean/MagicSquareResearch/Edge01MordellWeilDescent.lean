import MagicSquareResearch.Edge01SelmerKernel
import Mathlib.GroupTheory.Descent

/-! Power descent with arbitrary finite evaluation image on Edge01. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section

private theorem finite_index_of_range {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (f : G →+ A) (image : (Set.range f).Finite) : f.ker.FiniteIndex := by
  let _ : Finite f.range := image.to_subtype
  exact AddSubgroup.finiteIndex_ker f

theorem doubles_finiteIndex_of_finite_image (image : (Set.range etaleEvaluation).Finite) :
    (doubles DivisorClass).FiniteIndex := by
  have ker : etaleEvaluation.ker=doubles DivisorClass := by
    ext G
    exact etaleEvaluation_eq_zero_iff_double G
  rw [←ker]
  exact @finite_index_of_range DivisorClass EtaleSquareClasses _ _ etaleEvaluation image

/-- Only finiteness of the target of an injection is needed. -/
theorem doubles_finiteIndex_of_embedding {S : Type*} [Finite S]
    (e : Set.range etaleEvaluation ↪ S) : (doubles DivisorClass).FiniteIndex := by
  apply doubles_finiteIndex_of_finite_image
  let _ := Finite.of_injective _ e.injective
  exact Set.toFinite _

theorem finiteIndex_two_pow {G : Type*} [AddCommGroup G]
    (small : (doubles G).FiniteIndex) (n : ℕ) :
    (nsmulAddMonoidHom (α:=G) (2^n)).range.FiniteIndex := by
  induction n with
  | zero =>
    have top : (nsmulAddMonoidHom (α:=G) (2^0)).range=⊤ := by
      exact AddMonoidHom.range_eq_top.mpr (fun x => ⟨x,by simp⟩)
    rw [top]
    infer_instance
  | succ n ih =>
    let f := nsmulAddMonoidHom (α:=G) 2
    let H := (nsmulAddMonoidHom (α:=G) (2^n)).range
    have ranges : (nsmulAddMonoidHom (α:=G) (2^(n+1))).range=H.map f := by
      rw [←AddMonoidHom.range_comp]
      congr 1
      ext x
      simp only [AddMonoidHom.comp_apply,nsmulAddMonoidHom_apply,f,mul_nsmul,pow_succ]
    rw [ranges]
    let _ : H.FiniteIndex := ih
    have hs : (H ⊔ f.ker).FiniteIndex := AddSubgroup.finiteIndex_of_le le_sup_left
    exact ⟨by rw [AddSubgroup.index_map]; exact mul_ne_zero hs.index_ne_zero small.index_ne_zero⟩

/-- Finite index modulo two suffices even if the uniform translation slope exceeds four. -/
theorem fg_of_power_descent {G : Type*} [AddCommGroup G] {h : G → ℝ} [Northcott h]
    (small : (doubles G).FiniteIndex)
    {C L : ℝ} (nonneg : 0≤L)
    (lower : ∀ x, 4*h x-C≤h (2 • x))
    (translate : ∀ t, ∃ D : ℝ, ∀ x, h (t+x)≤L*h x+D) : AddGroup.FG G := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ)<4)
  have iter (m : ℕ) : ∃ D : ℝ, ∀ x, (4:ℝ)^m*h x-D≤h ((2^m : ℕ) • x) := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨D,H⟩ := ih
      refine ⟨4*D+C,fun x => ?_⟩
      rw [pow_succ (2:ℕ),mul_nsmul,pow_succ (4:ℝ)]
      nlinarith only [H x,lower ((2^m : ℕ) • x)]
  obtain ⟨D,hd⟩ := iter n
  apply AddCommGroup.fg_of_descent (h:=h) (c:=fun t => (translate (-t)).choose)
    nonneg hn (finiteIndex_two_pow small n) _ hd
  intro t x
  simpa only [neg_add_cancel_left] using (translate (-t)).choose_spec (t+x)

#print axioms doubles_finiteIndex_of_embedding
#print axioms fg_of_power_descent
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
