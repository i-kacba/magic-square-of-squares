import MagicSquareResearch.MixedKummerLocalMask
import MagicSquareResearch.MixedKummerAdditionMasks

/-! Produce the Kummer data used by the rank argument from reduced charts. -/
namespace MagicSquareCenter.MixedKummerNorm
open Polynomial MixedQuarticOrder MixedKummerReal MixedKummerAddition
open MixedCantorLog (Chart branch seed)
open MixedDescentImage (KummerData)
open MixedDyadicDivisors (Factors SquareClasses)
noncomputable section

/-- All arithmetic of the four-mask descent for a chart model. The geometric
inputs identify the chosen charts for addition and supply halves in the
kernel and membership in the span of the four local rows. -/
noncomputable def kummerDataOfCharts {J : Type*} [AddCommGroup J] {T P : J}
    (f : Factors) (chart : J → Chart)
    (valid : ∀ x, (chart x).u.Monic ∧ (chart x).u.natDegree≤2 ∧
      (chart x).u∣curve ℚ-(chart x).v^2)
    (tChart : chart T=branch) (pChart : chart P=seed)
    (addition : ∀ x y, CantorOutput (chart x).u (chart x).v (chart y).u (chart y).v
      (chart (x+y)).u)
    (rows : ∀ x, ∃ l, localRowsContain f (chart x).u l)
    (half : ∀ x, IsSquare (mumfordValue (chart x).u) → ∃ z, x=2 • z) : KummerData J T P := by
  classical
  choose l membership using rows
  have masks (x : J) := four_mumford_masks f (valid x).1 (valid x).2.1 (valid x).2.2
    (l x) (membership x)
  choose m q qn rep hits localEq using masks
  have endBit (x : J) : (m x).getLsbD 3=false := by
    rcases hits x with h|h|h|h <;> rw [h] <;> decide
  have N (x : J) : beta (chart x).u≠0 := beta_ne_zero (valid x).1 (by have := (valid x).2.1; omega)
  have cls (x : J) : namedClass (m x)=betaClass (chart x).u (N x) :=
    namedClass_of_mumford (N x) (endBit x) (qn x) (rep x)
  have maps := exact_global_images (endBit T) (endBit P)
    (by simpa only [tChart] using cls T) (by simpa only [pChart] using cls P)
  refine ⟨m,mask_add_of_cantor m chart (fun x => ⟨(valid x).1,(valid x).2.1⟩) endBit cls addition,
    ?_,fun x => ⟨BitVec.ofNat 4 (l x).val,localEq x⟩,?_,maps.1,maps.2⟩
  · intro x h
    apply half x
    have e : betaClass (chart x).u (N x)=1 := by
      rw [←cls,h]
      change (1 : SquareClasses K)*1*1=1
      rw [one_mul (1 : SquareClasses K),one_mul (1 : SquareClasses K)]
    obtain ⟨z,Z⟩ := (class_eq_one_iff _).mp e
    exact (isSquare_iff_exists_sq _).mpr ⟨z,Z.symm⟩
  · intro x _
    rcases hits x with h|h|h|h <;> rw [h] <;> decide

#print axioms kummerDataOfCharts
end
end MagicSquareCenter.MixedKummerNorm
