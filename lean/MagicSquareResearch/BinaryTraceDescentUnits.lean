import MagicSquareResearch.BinaryTraceDescentIntegers
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! The two classes of positive-norm units modulo squares. -/
namespace BinaryTraceDescent.CubicField

open NumberField
open scoped NumberField

noncomputable section

theorem theta_value : classRep .theta = 1+root^2 := by
  simp [classRep,representative,interpret]

theorem pi_value : classRep .pi = root^2+2*root+4 := by
  simp [classRep,representative,interpret]
  ring

theorem classRep_plain : classRep .plain = 1 := by
  simp [classRep,representative,interpret]

theorem classRep_thetaPi : classRep .thetaPi = classRep .theta * classRep .pi := by
  rw [classRep, classRep, classRep, ← interpret_mul root_relation]
  congr 1
  norm_num [representative,mulCoeffs]

theorem theta_norm : Algebra.norm ℤ (classRep .theta) = 1 := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Algebra.coe_norm_int,Int.cast_one]
  rw [theta_value]
  have E : (((1+root^2):O):K) = coords 1 0 1 := by simp [coords,interpret]
  rw [E]
  rw [norm_interpret,Matrix.det_fin_three]
  norm_num [Matrix.cons_val_two]

theorem pi_norm : Algebra.norm ℤ (classRep .pi) = 25 := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Algebra.coe_norm_int,Int.cast_ofNat]
  change Algebra.norm ℚ (coords 4 2 1) = 25
  rw [norm_interpret,Matrix.det_fin_three]
  norm_num [Matrix.cons_val_two]

theorem five_product : (1-root)*classRep .pi = 5 := by
  rw [pi_value]
  exact pi_relation root_relation

private theorem theta_isUnit : IsUnit (classRep .theta) := by
  rw [theta_value]
  have h := theta_relation root_relation
  refine isUnit_iff_exists_inv.mpr ⟨(1+root^2)^2-1,?_⟩
  linear_combination h

private def thetaUnit : Oˣ := theta_isUnit.unit

private theorem thetaUnit_val : (thetaUnit:O) = classRep .theta :=
  theta_isUnit.unit_spec

theorem theta_nonsquare : ¬ ∃ z : O, classRep .theta = z^2 := by
  rintro ⟨z,Z⟩
  have V : (thetaUnit:O)*(↑thetaUnit⁻¹:O) = 1 := by simp
  have H : classRep .theta*((↑thetaUnit⁻¹:O)*z)^2 = 1 := by
    conv_lhs => rw [← thetaUnit_val]
    rw [mul_pow,← Z,← thetaUnit_val]
    linear_combination ((thetaUnit:O)*(↑thetaUnit⁻¹:O)+1)*V
  have P : InClass 1 1 0 .theta := (inClass_iff 1 1 0 .theta).2
    ⟨(↑thetaUnit⁻¹:O)*z, by simpa [numerator] using H.symm⟩
  exact one_not_theta (A:=1) (B:=0) (C:=1) ⟨1,0,by norm_num⟩ (by norm_num [weightedCubic]) P

private theorem unitRank : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    real_places,complex_places]

private def unitIndex : Fin (NumberField.Units.rank K) := ⟨0, by rw [unitRank]; decide⟩

private def generator : Oˣ := NumberField.Units.fundSystem K unitIndex

private theorem signed_zpow (u : Oˣ) :
    ∃ (e : Oˣ) (k : ℤ), (e=1 ∨ e= -1) ∧ u=e*generator^k := by
  obtain ⟨⟨e,f⟩,hf⟩ := (NumberField.Units.exist_unique_eq_mul_prod K u).exists
  refine ⟨e,f unitIndex,NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank (by rw [degree]; decide) e,?_⟩
  rw [hf]
  congr 1
  unfold generator
  refine Finset.prod_eq_single unitIndex (fun j _ hj => (hj ?_).elim) (fun h => (h (Finset.mem_univ _)).elim)
  apply Fin.ext
  have H : j.val < 1 := j.isLt.trans_le unitRank.le
  change j.val = 0
  omega

private theorem norm_neg_one : Algebra.norm ℤ (-1:O) = -1 := by
  have H := Algebra.norm_algebraMap_of_basis integerBasis (-1:ℤ)
  simpa using H

private theorem square_of_even_zpow {u e : Oˣ} {k : ℤ}
    (hu : Algebra.norm ℤ (u:O) = 1) (he : e=1 ∨ e= -1)
    (hk : Even k) (U : u=e*generator^k) : ∃ z : O, (u:O) = z^2 := by
  obtain ⟨j,rfl⟩ := hk
  let z : O := ((generator^j : Oˣ):O)
  rw [zpow_add] at U
  rcases he with rfl | rfl
  · refine ⟨z,?_⟩
    simpa [pow_two,z] using congrArg (fun t : Oˣ => (t:O)) U
  · have E : (u:O) = (-1:O)*z^2 := by
      simpa [pow_two,z] using congrArg (fun t : Oˣ => (t:O)) U
    rw [E,map_mul,map_pow,norm_neg_one] at hu
    nlinarith only [hu,sq_nonneg (Algebra.norm ℤ z)]

/-- A unit of norm one is a square or theta times a square. -/
theorem norm_one_unit_classes (u : Oˣ) (hu : Algebra.norm ℤ (u:O)=1) :
    (∃ z : O, (u:O)=z^2) ∨ ∃ z : O, (u:O)=classRep .theta*z^2 := by
  obtain ⟨e,k,E,U⟩ := signed_zpow u
  rcases Int.even_or_odd k with even | odd
  · exact Or.inl (square_of_even_zpow hu E even U)
  · obtain ⟨f,l,F,T⟩ := signed_zpow thetaUnit
    have N : Algebra.norm ℤ (thetaUnit:O)=1 := by rw [thetaUnit_val,theta_norm]
    have oddl : Odd l := by
      rcases Int.even_or_odd l with even | odd
      · have H := square_of_even_zpow N F even T
        rw [thetaUnit_val] at H
        exact (theta_nonsquare H).elim
      · exact odd
    let v := u/thetaUnit
    have V : v = e*f⁻¹*generator^(k-l) := by
      dsimp [v]
      rw [U,T,div_eq_mul_inv,zpow_sub,mul_inv_rev]
      apply Units.ext
      simp only [Units.val_mul]
      ring
    have w : (v:O)*classRep .theta = (u:O) := by
      rw [← thetaUnit_val]
      change ((v*thetaUnit:Oˣ):O) = _
      rw [div_mul_cancel]
    have Nv : Algebra.norm ℤ (v:O)=1 := by
      have W := congrArg (Algebra.norm ℤ) w
      simpa only [map_mul,theta_norm,mul_one,hu] using W
    have EF : e*f⁻¹=1 ∨ e*f⁻¹= -1 := by
      rcases E with rfl | rfl <;> rcases F with rfl | rfl <;> simp
    have difference : Even (k-l) := by
      obtain ⟨i,hi⟩ := odd
      obtain ⟨j,hj⟩ := oddl
      exact ⟨i-j,by omega⟩
    obtain ⟨z,Z⟩ := square_of_even_zpow Nv EF difference V
    exact Or.inr ⟨z,by rw [← w,Z,mul_comm]⟩

#print axioms theta_nonsquare
#print axioms theta_norm
#print axioms pi_norm
#print axioms five_product
#print axioms norm_one_unit_classes
end
end BinaryTraceDescent.CubicField

