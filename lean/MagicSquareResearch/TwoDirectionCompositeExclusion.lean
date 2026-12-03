import MagicSquareResearch.TwoDirectionCompositeRows
import MagicSquareResearch.TwoDirectionCompositeCorner
import MagicSquareResearch.TwoDirectionCompositeEdges

/-! No separated layout can have two coherent aggregate directions. -/
namespace TwoDirectionComposite

open MagicSquareCenter ThreePrimeResidual

/-- Two groups of regular words with different nonregular columns cannot
realize the four distinct nonzero magnitudes of a square. -/
theorem excluded (P Q : Block)
    (cop : (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs)
    (ne : P.omitted≠Q.omitted) {x y : ℤ}
    (fit : ∀ j, |offset (P.word j*Q.word j)|=|directions x y j|)
    (nz : ∀ j, directions x y j≠0)
    (distinct : Function.Injective (fun j => |directions x y j|)) : False := by
  have pEdge := exception_is_edge P Q cop fit nz distinct
  have swap (j : Fin 4) : |offset (Q.word j*P.word j)|=|directions x y j| := by
    simpa only [mul_comm] using fit j
  have qEdge := exception_is_edge Q P cop.symm swap nz distinct
  exact edges_excluded P Q cop ne fit distinct pEdge qEdge

/-- The version for already assembled Gaussian words with a signed layout. -/
theorem excluded_layout (P Q : Block)
    (cop : (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs)
    (ne : P.omitted≠Q.omitted)
    (layout : Layout (offset (P.word 0*Q.word 0)) (offset (P.word 1*Q.word 1))
      (offset (P.word 2*Q.word 2)) (offset (P.word 3*Q.word 3)))
    (nz : ∀ j, offset (P.word j*Q.word j)≠0)
    (distinct : Function.Injective (fun j => |offset (P.word j*Q.word j)|)) : False := by
  obtain ⟨x,y,h0,h1,h2,h3⟩ := layout
  have fit (j : Fin 4) : |offset (P.word j*Q.word j)|=|directions x y j| := by
    fin_cases j
    · exact (abs_eq_abs.mpr h0).symm
    · exact (abs_eq_abs.mpr h1).symm
    · exact abs_eq_abs.mpr h2
    · exact abs_eq_abs.mpr h3
  apply excluded P Q cop ne fit
  · intro j hz
    exact nz j (abs_eq_zero.mp ((fit j).trans (by simp [hz])))
  · intro i j h
    exact distinct ((fit i).trans (h.trans (fit j).symm))

#print axioms excluded
#print axioms excluded_layout
end TwoDirectionComposite
