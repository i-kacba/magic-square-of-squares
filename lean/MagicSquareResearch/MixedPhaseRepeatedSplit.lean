import MagicSquareResearch.SquarefreeMixedPoint
import MagicSquareResearch.ResidueBranches

/-! A nontrivial relation on a scaled board requires a repeated split prime in its primitive center. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords

theorem repeated_split_of_relation (H : MixedGenusTwo.DiskUniqueness)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    {n : Fin 4 → ℤ} (ne : n≠0) (rel : (∏ j, gaussPhase (w j)^n j)^4=1) :
    ∃ (d k p : ℕ) (u v : ℤ), e=k*d ∧ 0<d ∧ p.Prime ∧ p%4=1 ∧ p^2∣d ∧
      Primitive (grid ((d:ℤ)^2) u v) ∧
      ∀ i j, g i j=(k:ℤ)^2*grid ((d:ℤ)^2) u v i j := by
  obtain ⟨he,normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,k,u,v,z,eq,dp,prim,inj,square,norm,fits,scale,phase⟩ :=
    AllScalesPhase.primitive_words he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq) w wn fit
  have dsf : ¬Squarefree d := by
    intro sf
    have matching (j) : |offset (z j)|=|directions
        (grid ((d:ℤ)^2) u v 0 0-grid ((d:ℤ)^2) u v 1 1)
        (grid ((d:ℤ)^2) u v 0 2-grid ((d:ℤ)^2) u v 1 1) j| := by
      simpa [grid] using fits j
    have E := independent_phases_of_disk_uniqueness H (grid_lines ((d:ℤ)^2) u v)
      rfl sf inj square z norm matching n
    exact ne (E.mp (by simpa only [phase] using rel))
  rw [Nat.squarefree_iff_prime_squarefree] at dsf
  push Not at dsf
  obtain ⟨p,hp,pd⟩ := dsf
  have pd' : p∣d := (dvd_mul_right p p).trans pd
  refine ⟨d,k,p,u,v,eq,dp,hp,primitive_center_prime_mod_four hp pd' prim square,
    by simpa only [pow_two] using pd,prim,?_⟩
  have U := scale (0:Fin 4)
  have V := scale (1:Fin 4)
  change g 0 0-g 1 1=(k:ℤ)^2*u at U
  change g 0 2-g 1 1=(k:ℤ)^2*v at V
  intro i j
  rw [congrFun (congrFun normal i) j,U,V,eq]
  fin_cases i <;> fin_cases j <;> simp [grid] <;> ring

#print axioms repeated_split_of_relation
end MagicSquareCenter.PhaseRelations
