import MagicSquareResearch.EdgeBinaryQuarticCornerNorm
import MagicSquareResearch.EdgeBinaryQuarticMerge

/-! The integral coordinates of the very same signed upper lift. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open MagicSquares.Witness.SmoothEdge MagicSquares.Witness.EdgeSieve
open MagicSquares.Witness.EdgeSieve.FinitePole

def integralLift (R S U : ℚ) : Coordinates :=
  ⟨R.num,S.num,U.num,R.den⟩

theorem integral_lift_equations {R S U : ℚ} (q : CoupledQuartics R S U) :
    (integralLift R S U).equations :=
  coupled_integral_equations q

theorem integral_lift_height {f : ℕ} {R S U : ℚ}
    (bs : 2 ∣ S.num.natAbs) (cu : 2 ∣ U.num.natAbs)
    (height : f = (R.den*R.num.natAbs)*((S.num.natAbs/2)*(U.num.natAbs/2))) :
    (integralLift R S U).H = 160*(f : ℤ)^2 := by
  obtain ⟨B,eB⟩ := bs
  obtain ⟨C,eC⟩ := cu
  have K : (integralLift R S U).K.natAbs = 4*f := by
    simp only [Coordinates.K, integralLift,Int.natAbs_mul,Int.natAbs_natCast]
    rw [height,eB,eC]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    ring
  have E := congrArg (fun n : ℕ => (n : ℤ)^2) K
  rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (by positivity)] at E
  unfold Coordinates.H
  push_cast at E
  nlinarith only [E]

/-- Changing the sign of the cover ordinate changes both corner products
by the same sign. The lift and the two corner products stay fixed. -/
theorem signed_corners_of_integral_lift {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y)
    (et : t=1309*R^4) (es : t+51=85*S^4) (eu : t+4851=385*U^4) :
    let s := integralLift R S U
    ∃ η : ℚ, η^2=1 ∧ signedB t y=η*s.coord s.M ∧ signedC t y=η*s.coord s.L := by
  intro s
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,
    by linear_combination (eu-et)/77⟩
  let J := 6545*(R*S*U)^2
  have tt := h.1
  have jpos : 0<J := by
    have r0 : R≠0 := by intro z; rw [z] at et; norm_num at et; linarith
    have s0 : S≠0 := by intro z; rw [z] at es; norm_num at es; linarith
    have u0 : U≠0 := by intro z; rw [z] at eu; norm_num at eu; linarith
    exact mul_pos (by decide) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero r0 s0) u0))
  have Jsq : y^2=J^2 := by
    rw [h.2.2.1,es,eu,et]
    dsimp [J]
    ring
  obtain ⟨sd,ud⟩ := coupled_common_denominator q
  have re := R.num_div_den.symm
  have se := S.num_div_den.symm
  have ue := U.num_div_den.symm
  rw [←sd] at se
  rw [←ud] at ue
  have D0 : (R.den : ℚ)≠0 := by exact_mod_cast R.den_ne_zero
  have heq : 2*J = 1309*(s.H:ℚ)/(R.den:ℚ)^8 := by
    dsimp [J,s,Coordinates.H,Coordinates.K,integralLift]
    push_cast
    conv_lhs => rw [re,se,ue]
    field_simp [D0] <;> ring
  have hnon : (s.H : ℚ)≠0 := by
    intro z
    rw [z] at heq
    norm_num at heq
    linarith
  have r8 : t = 1309*(R.num:ℚ)^4/(R.den:ℚ)^4 := by
    rw [et]
    conv_lhs => rw [re]
    ring
  have bm : ((t+51)^2+244800)/(2*J)=s.coord s.M := by
    rw [r8,heq]
    simp only [s,integralLift,Coordinates.coord,Coordinates.M, Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] at hnon ⊢
    field_simp [D0,hnon] <;> ring
  have cl : ((t+4851)^2-23284800)/(2*J)=s.coord s.L := by
    rw [r8,heq]
    simp only [s,integralLift,Coordinates.coord,Coordinates.L,Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] at hnon ⊢
    field_simp [D0,hnon] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp Jsq with hy|hy
  · exact ⟨1,by norm_num,by simpa [signedB,hy] using bm,by simpa [signedC,hy] using cl⟩
  · refine ⟨-1,by norm_num,?_,?_⟩
    · simpa [signedB,hy,mul_neg,div_neg] using congrArg Neg.neg bm
    · simpa [signedC,hy,mul_neg,div_neg] using congrArg Neg.neg cl

#print axioms integral_lift_height
#print axioms signed_corners_of_integral_lift

end MagicSquareCenter.EdgeBinaryQuartic
