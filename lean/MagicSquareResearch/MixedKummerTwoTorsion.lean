import MagicSquareResearch.MixedKummerPicard

/-! The rational two-torsion of the mixed genus-two affine class group. -/
namespace MagicSquareCenter.MixedKummerPicard
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal
noncomputable section

private theorem fixed_chart {A : Chart} (v : Valid A) (h : 2 • classOf A=0) : A=branch := by
  have E : classOf A=classOf (conjugate A) :=
    add_left_cancel ((two_nsmul (classOf A) ▸ h).trans (classOf_add_conjugate v).symm)
  have f := valid_class_injective v (conjugate_valid v) E
  have ordinate : A.v= -A.v := congrArg Chart.v f
  have twice : (2:ℚ[X])*A.v=0 := by linear_combination ordinate
  have z : A.v=0 := (mul_eq_zero.mp twice).resolve_left (by norm_num)
  have div : A.u∣MixedKummerReal.curve ℚ := by
    rw [MixedHalvingConic.curve_eq_cantor]
    simpa [z] using v.2.2.2.2
  have cop : IsCoprime A.u (MixedQuarticOrder.poly ℚ) := by
    apply IsCoprime.symm
    apply MixedQuarticOrder.poly_irreducible.coprime_iff_not_dvd.mpr
    intro hd
    have d := natDegree_le_of_dvd hd v.1.ne_zero
    rw [MixedQuarticOrder.poly_natDegree] at d
    have := v.2.2.1
    omega
  have x : A.u∣(X:ℚ[X]) := cop.dvd_of_dvd_mul_right div
  have e : A.u=X := by
    rcases irreducible_X.dvd_iff.mp x with unit|assoc
    · have d := natDegree_eq_zero_of_isUnit unit
      have := v.2.1
      omega
    · exact eq_of_monic_of_associated v.1 monic_X assoc.symm
  cases A with
  | mk U V =>
    change U=X at e
    change V=0 at z
    change Chart.mk U V=Chart.mk X 0
    rw [e,z]

/-- Every rational class killed by two is the identity or the class of (0,0). -/
theorem affine_two_torsion (G : AffinePicard) :
    2 • G=0 ↔ G=0 ∨ G=classOf branch := by
  constructor
  · intro h
    rcases zero_or_valid_chart G with rfl|⟨A,v,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (congrArg classOf (fixed_chart v h))
  · rintro (rfl|rfl)
    · simp
    · simpa only [two_nsmul] using classOf_branch_two

#print axioms affine_two_torsion
end
end MagicSquareCenter.MixedKummerPicard
