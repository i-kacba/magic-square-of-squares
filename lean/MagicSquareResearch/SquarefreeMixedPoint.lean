import MagicSquareResearch.MixedPairHalfPhysical
import MagicSquareResearch.SquarefreeDoublePair
import MagicSquareResearch.MixedGenusTwo
import MagicSquareResearch.AllScalesPhaseLattice

/-! A nontrivial phase relation on the original eight lines forces a rational
point on the common mixed curve away from the three axis parameters. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords SquarefreeDoublePair MixedPairHalf

def HasMixedPoint : Prop :=
  ∃ u y s : ℚ, u≠0 ∧ u^2≠1 ∧ y^2=mixedOctic u ∧ s^2=1+u^2

private theorem mixed_positions {a b : ℚ} {i j : Fin 4} (H : MixedLayoutTest a b i j) :
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) := by
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim H

theorem rank_three_implies_mixed_point {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) : HasMixedPoint := by
  obtain ⟨_,σ,_,_,_,_,T⟩ := residual_balanced_layout he sf prim distinct sq π idx norm bound fit rank
  have mixed := mixed_positions (mixed_layout_of_balanced (σ.symm.injective.ne (by decide)) T)
  exact balanced_layout_mixed_curve he _ (columnWords_norm he π idx norm bound) fit mixed T

/-- This implication concerns the phases of the original four supplied words
and permits every grid scale. -/
theorem squarefree_relation_implies_mixed_point_of_lines {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (sf : Squarefree e)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    {n : Fin 4 → ℤ} (ne : n≠0) (rel : (∏ j, gaussPhase (w j)^n j)^4=1) :
    HasMixedPoint := by
  obtain ⟨he,normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,k,a,b,z,root,pos,prim,inj,square,norm,fits,_,phase⟩ :=
    AllScalesPhase.primitive_words he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq) w wn fit
  have dsf : Squarefree d := Squarefree.squarefree_of_dvd (root ▸ dvd_mul_left d k) sf
  obtain ⟨π,idx,v,N,B,U,F,sub,_⟩ := physical_word_phase_relations pos prim inj square z norm fits
  have cols (j) : |offset (columnWords π (fun i => d.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fits]
  have relation : (∏ j, gaussPhase (z j)^n j)^4=1 := by simpa only [phase] using rel
  let M := valuationMatrix d idx
  let K := LinearMap.ker M.mulVecLin
  have mem : (fun j => (n j:ℚ))∈K := sub (Submodule.subset_span ⟨n,rfl,relation⟩)
  have nonbot : K≠⊥ := by
    intro E
    rw [E,Submodule.mem_bot] at mem
    exact SquarefreeResidualProfiles.cast_ne_zero ne mem
  have dim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank+Module.finrank ℚ K=Module.finrank ℚ (Fin 4 → ℚ) at dim
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  have Kpos : Module.finrank ℚ K≠0 := fun h => nonbot (Submodule.finrank_eq_zero.mp h)
  exact rank_three_implies_mixed_point pos dsf prim inj square π idx N B cols (by change M.rank≤3; omega)

/-- The arithmetic hypothesis concerns only rational points in two residue disks
of the explicit genus-two curve. -/
theorem rank_four_of_disk_uniqueness (H : MixedGenusTwo.DiskUniqueness)
    {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|) :
    (valuationMatrix e idx).rank=4 := by
  by_cases low : (valuationMatrix e idx).rank≤3
  · obtain ⟨_,_,_,un,_,Y,S⟩ := rank_three_implies_mixed_point he sf prim distinct sq π idx norm bound fit low
    exact (MixedGenusTwo.excluded_of_disk_uniqueness H un Y S).elim
  · have cap := (valuationMatrix e idx).rank_le_card_width
    rw [Fintype.card_fin] at cap
    omega

theorem independent_phases_of_disk_uniqueness (H : MixedGenusTwo.DiskUniqueness)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (sf : Squarefree e)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (n : Fin 4 → ℤ) : (∏ j, gaussPhase (w j)^n j)^4=1 ↔ n=0 := by
  refine ⟨fun rel => ?_,fun hn => by simp [hn]⟩
  by_contra ne
  obtain ⟨_,_,_,un,_,Y,S⟩ := squarefree_relation_implies_mixed_point_of_lines
    lines center sf distinct sq w wn fit ne rel
  exact MixedGenusTwo.excluded_of_disk_uniqueness H un Y S

#print axioms rank_four_of_disk_uniqueness
#print axioms independent_phases_of_disk_uniqueness
#print axioms rank_three_implies_mixed_point
#print axioms squarefree_relation_implies_mixed_point_of_lines
end MagicSquareCenter.PhaseRelations
