import MagicSquareResearch.MixedMordellWeilHeight
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! The finite-generation step after weak descent and the Kummer height estimates. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry
open scoped Pointwise
noncomputable section

def CosetRepresentatives (T P : AffinePicard) : Set AffinePicard := {0,T,P,T+P}

def FourCosets (T P : AffinePicard) : Prop :=
  ∀ x : AffinePicard, ∃ z : AffinePicard,
    x=2 • z ∨ x=T+2 • z ∨ x=P+2 • z ∨ x=(T+P)+2 • z

private def doubling : AffinePicard →+ AffinePicard := nsmulAddMonoidHom 2

private theorem covers_of_four_cosets {T P : AffinePicard} (hc : FourCosets T P) :
    CosetRepresentatives T P + (doubling.range : Set AffinePicard)=Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨z,E⟩ := hc x
  have H (t : AffinePicard) (ht : t∈CosetRepresentatives T P) (e : x=t+2 • z) :
      x∈CosetRepresentatives T P + (doubling.range : Set AffinePicard) :=
    Set.mem_add.mpr ⟨t,ht,doubling z,⟨z,rfl⟩,e.symm⟩
  rcases E with e|e|e|e
  · exact H 0 (by simp [CosetRepresentatives]) (by simpa using e)
  · exact H T (by simp [CosetRepresentatives]) e
  · exact H P (by simp [CosetRepresentatives]) e
  · exact H (T+P) (by simp [CosetRepresentatives]) e

/-- Northcott and weak descent reduce finite generation to one lower bound
for doubling and one estimate for translating by a coset representative. -/
theorem moduleFinite_of_kummer_estimates {T P : AffinePicard} (cosets : FourCosets T P) (C : ℝ)
    (doublingLower : ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x))
    (translation : ∀ t∈CosetRepresentatives T P, ∀ x,
      kummerHeight x≤2*kummerHeight (t+x)+C) : Module.Finite ℤ AffinePicard := by
  let _ : Northcott kummerHeight := northcott_kummerHeight
  apply Module.Finite.iff_addGroup_fg.mpr
  refine AddGroup.fg_of_descent (f := doubling) ?_ (a := 2) (b := 4) (c := C)
    (by norm_num) (by norm_num) (by simp [CosetRepresentatives])
    (covers_of_four_cosets cosets) translation doublingLower
  intro U x hx
  obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
  exact U.nsmul_mem hy 2

/-- The usual uniform approximate parallelogram law supplies both estimates. -/
theorem moduleFinite_of_kummer_parallelogram {T P : AffinePicard} (cosets : FourCosets T P) (C : ℝ)
    (par : ∀ x y, |kummerHeight (x+y)+kummerHeight (x-y)-
      2*(kummerHeight x+kummerHeight y)|≤C) : Module.Finite ℤ AffinePicard := by
  let h := kummerHeight
  let D := max (2*h 0+C) (max (2*h (-T)+C) (max (2*h (-P)+C) (2*h (-(T+P))+C)))
  apply moduleFinite_of_kummer_estimates cosets D
  · intro x
    have H := (abs_le.mp (par x x)).1
    rw [sub_self,←two_nsmul] at H
    have Hd : 2*h 0+C≤D := le_max_left _ _
    dsimp [h] at Hd
    linarith [kummerHeight_nonneg 0]
  · intro t ht x
    have H := (abs_le.mp (par (t+x) (-t))).2
    rw [show t+x+(-t)=x by abel] at H
    have nonneg := kummerHeight_nonneg (t+x-(-t))
    have Hd : 2*h (-t)+C≤D := by
      simp only [CosetRepresentatives,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · simpa only [neg_zero] using (show 2*h 0+C≤D from le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    dsimp [h] at Hd
    linarith

/-- A canonical height within a bounded distance of the displayed height
is another way to supply the required estimate. -/
theorem moduleFinite_of_canonical_height {T P : AffinePicard} (cosets : FourCosets T P)
    (canonical : AffinePicard → ℝ) (B : ℝ)
    (compare : ∀ x, |kummerHeight x-canonical x|≤B)
    (par : ∀ x y, canonical (x+y)+canonical (x-y)=2*(canonical x+canonical y)) :
    Module.Finite ℤ AffinePicard := by
  apply moduleFinite_of_kummer_parallelogram cosets (6*B)
  intro x y
  have ep := abs_le.mp (compare (x+y))
  have em := abs_le.mp (compare (x-y))
  have ex := abs_le.mp (compare x)
  have ey := abs_le.mp (compare y)
  exact abs_le.mpr ⟨by linarith [par x y, ep.1, em.1, ex.2, ey.2],
    by linarith [par x y, ep.2, em.2, ex.1, ey.1]⟩

#print axioms moduleFinite_of_canonical_height
#print axioms moduleFinite_of_kummer_estimates
#print axioms moduleFinite_of_kummer_parallelogram

end
end MagicSquareCenter.MixedMordellWeil

