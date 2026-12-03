import MagicSquareResearch.MixedMordellWeilCoordinates

/-! The polar formula for the fourth coordinate over a splitting field. -/
namespace MagicSquareCenter.MixedMordellWeil

open Polynomial MixedCantorLog MixedMumfordNormal
noncomputable section

private theorem eval₂_curve {F : Type*} [Field F] [CharZero F] (w : F) :
    curve.eval₂ (Rat.castHom F) w=mixedModel w := by
  simp only [curve,poly,mixedModel,eval₂_add,eval₂_mul,eval₂_X,eval₂_zero,eval₂_one,eval₂_ofNat,
    eval₂_neg,map_zero,map_one,map_ofNat,map_neg]
  ring

/-- On a degree-two Mumford chart, the two roots of the abscissa polynomial
give the usual fourth Kummer coordinate. The identity after clearing its
denominator also holds when the abscissae coincide. -/
theorem chart_polar_identity {F : Type*} [Field F] [CharZero F] {A : Chart}
    (sa : Semi A) (d : A.u.natDegree=2) {x z : F}
    (hs : x+z = -(A.u.coeff 1 : F)) (hp : x*z=(A.u.coeff 0 : F)) :
    (x-z)^2*(coordinates A 3 : F)=polar (x+z) (x*z)-
      2*(A.v.eval₂ (Rat.castHom F) x)*(A.v.eval₂ (Rat.castHom F) z) := by
  have sum : (A.u.coeff 1 : F)= -(x+z) := by rw [hs,neg_neg]
  have uAt (w : F) : A.u.eval₂ (Rat.castHom F) w=(w-x)*(w-z) := by
    conv_lhs => rw [monic_quadratic_eq sa.1 d]
    simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    change w^2+(A.u.coeff 1 : F)*w+(A.u.coeff 0 : F)=_
    rw [sum,←hp]
    ring
  have vAt (w : F) :
      A.v.eval₂ (Rat.castHom F) w=(A.v.coeff 0 : F)+(A.v.coeff 1 : F)*w := by
    have h := semi_natDegree sa (by omega)
    have nd : A.v.natDegree≤1 := by omega
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one nd]
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X]
    apply add_comm
  obtain ⟨q,hq⟩ := sa.2.2
  have yAt (w : F) (e : A.u.eval₂ (Rat.castHom F) w=0) :
       ((A.v.coeff 0 : F)+(A.v.coeff 1 : F)*w)^2=mixedModel w := by
    have E := congrArg (eval₂ (Rat.castHom F) w) hq
    rw [eval₂_sub,eval₂_pow,eval₂_mul,eval₂_curve,e,zero_mul,sub_eq_zero] at E
    rw [←vAt]
    exact E.symm
  have coord : (coordinates A 3 : F)=fourth (x+z) (x*z) (A.v.coeff 1 : F) := by
    simp only [coordinates,if_pos d]
    change ((fourth (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 1) : ℚ) : F)=_
    rw [hs,hp]
    simp [fourth]
  rw [coord,vAt,vAt]
  exact fourth_polar_identity (yAt x (by simp [uAt])) (yAt z (by simp [uAt]))

#print axioms chart_polar_identity

end
end MagicSquareCenter.MixedMordellWeil

