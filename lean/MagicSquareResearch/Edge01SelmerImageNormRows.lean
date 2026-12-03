import MagicSquareResearch.Edge01SelmerImageNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Arithmetic form of the norm equations for rational pairs representing
the two actual quadratic square classes. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

open Polynomial Edge01Abel Edge01SelmerRank
open MagicSquareCenter.MixedDyadicDivisors (squareClass)
noncomputable section

def pairValue (n : ℕ) (u : ℚ × ℚ) : QuadraticField n :=
  algebraMap ℚ (QuadraticField n) u.1+
    algebraMap ℚ (QuadraticField n) u.2*quadraticGenerator n

/-- This is the norm polynomial used by the finite rational-pair rows. -/
theorem pair_norm (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (u : ℚ × ℚ) :
    Algebra.norm ℚ (pairValue n u)=u.1^2-(n:ℚ)*u.2^2 := by
  let B := quadraticPowerBasis n
  let _ : FiniteDimensional ℚ (QuadraticField n) := B.finite
  rcases u with ⟨c,d⟩
  by_cases z : d=0
  · subst d
    simp only [pairValue,map_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero]
    rw [Algebra.norm_algebraMap,B.finrank,quadraticPowerBasis_dim n nsq]
  · let t := algebraMap ℚ (QuadraticField n) (-d)*quadraticGenerator n
    have H := quadratic_branch_charpoly n nsq (-d) (neg_ne_zero.mpr z)
    change (Algebra.leftMulMatrix B.basis t).charpoly=X^2-C ((-d)^2*n) at H
    have E : (Algebra.leftMulMatrix B.basis t).charpoly.eval c=
        Algebra.norm ℚ (algebraMap ℚ (QuadraticField n) c-t) := by
      rw [Algebra.norm_eq_matrix_det B.basis,map_sub,AlgHom.commutes,Matrix.eval_charpoly]
      rfl
    have T : algebraMap ℚ (QuadraticField n) c-t=pairValue n (c,d) := by
      simp [t,pairValue]
    rw [T,H] at E
    rw [←E]
    simp only [eval_sub,eval_pow,eval_X,eval_C,neg_sq]
    ring

/-- The rational inputs to the seven norm equations have positive sign
and even integer valuation, whenever the three pairs give the actual
square classes. This holds at every rational prime. -/
theorem norm_rows (G : DivisorClass) (q : ℚ) (u w : ℚ × ℚ)
    (q0 : q≠0) (u0 : pairValue 105 u≠0) (w0 : pairValue 385 w≠0)
    (hq : Additive.ofMul (squareClass q q0)=(etaleEvaluation G).1)
    (hu : Additive.ofMul (squareClass (pairValue 105 u) u0)=(etaleEvaluation G).2.1)
    (hw : Additive.ofMul (squareClass (pairValue 385 w) w0)=(etaleEvaluation G).2.2) :
    let N := q*(u.1^2-(↑(105:ℕ):ℚ)*u.2^2)*(w.1^2-(↑(385:ℕ):ℚ)*w.2^2)
    0<N ∧ ∀ p : ℕ, p.Prime → Even (padicValRat p N) := by
  have nA : ¬IsSquare (105:ℚ) := by decide +kernel
  have nB : ¬IsSquare (385:ℚ) := by decide +kernel
  have H := representative_norm_square G q0 u0 w0 hq hu hw
  have nn := mul_ne_zero (mul_ne_zero q0 (norm_nonzero u0)) (norm_nonzero w0)
  rw [pair_norm 105 nA,pair_norm 385 nB] at H nn
  dsimp only
  obtain ⟨s,S⟩ := H.exists_sq
  have hs : s≠0 := by
    intro z
    exact nn (S.trans (by simp [z]))
  rw [S]
  refine ⟨sq_pos_of_ne_zero hs,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.pow]
  exact ⟨padicValRat p s,by push_cast; ring⟩

#print axioms pair_norm
#print axioms norm_rows
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

