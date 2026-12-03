import MagicSquareResearch.Edge01AbelCantorTransfer
import MagicSquareResearch.Edge01AbelCantorStarts

/-! Initial exact charts and their reductions in the local coefficient ring. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Polynomial Edge01Abel
noncomputable section

private theorem lift_chart_valid (Q : Chart) {u v : R[X]} (um : u.Monic)
    (hu : u.map rational=Q.u) (hv : v.map rational=Q.v) : u∣model-v^2 := by
  apply (modByMonic_eq_zero_iff_dvd um).mp
  apply Polynomial.map_injective rational Subtype.val_injective
  rw [map_modByMonic rational um,Polynomial.map_sub,Polynomial.map_pow,
    map_curve,hu,hv,Polynomial.map_zero]
  exact (modByMonic_eq_zero_iff_dvd Q.monic).mpr Q.valid

private theorem exact_eq (A : IntegralChart) (Q : Chart)
    (hu : A.u.map rational=Q.u) (hv : A.v.map rational=Q.v) : A.exact=Q := by
  cases Q
  cases A
  simp only [IntegralChart.exact] at *
  congr

def integralBranch : IntegralChart where
  u := X
  v := 0
  monic := monic_X
  v_small := by rw [natDegree_zero,natDegree_X]; decide
  valid := lift_chart_valid branch monic_X (map_X _) (Polynomial.map_zero _)

theorem integralBranch_eq : integralBranch.exact=branch :=
  exact_eq _ _ (map_X _) (Polynomial.map_zero _)

theorem integralBranch_data : integralBranch.u.natDegree=1 ∧
    integralBranch.u.map reduction=X ∧ integralBranch.v.map reduction=0 := by
  exact ⟨natDegree_X,map_X _,Polynomial.map_zero _⟩

private theorem translated_u : (quadratic 0 (-1:R)).map rational=translatedSeed.u := by
  rw [map_quadratic,map_zero,map_neg,map_one]
  change X^2+C (-1:ℚ)*X+C 0=X*(X-C 1)
  simp only [map_zero,map_neg,map_one,zero_add,add_zero]
  ring

private theorem translated_v : (linear 0 (3:R)).map rational=translatedSeed.v := by
  rw [map_linear,map_zero,map_ofNat]
  change C (0:ℚ)+C 3*X=C 3*X
  rw [map_zero,zero_add]

private theorem linear_small (a b : R) : (linear a b).natDegree < 2 := by
  unfold linear
  have H := natDegree_add_le (Polynomial.C a) (Polynomial.C b*X)
  have E := natDegree_mul_le (p:=Polynomial.C b) (q:=(X:R[X]))
  rw [natDegree_C,natDegree_X] at E
  rw [natDegree_C] at H
  omega

def integralTranslated : IntegralChart where
  u := quadratic 0 (-1)
  v := linear 0 3
  monic := quadratic_monic ..
  v_small := by rw [quadratic_degree]; exact linear_small ..
  valid := lift_chart_valid translatedSeed (quadratic_monic ..) translated_u translated_v

theorem integralTranslated_eq : integralTranslated.exact=translatedSeed :=
  exact_eq _ _ translated_u translated_v

theorem integralTranslated_data : integralTranslated.u.natDegree=2 ∧
    integralTranslated.u.map reduction=quadratic 0 1848 ∧
    integralTranslated.v.map reduction=linear 0 3 := by
  refine ⟨quadratic_degree ..,?_,?_⟩
  · change (quadratic 0 (-1:R)).map reduction=_
    rw [map_quadratic,map_zero,map_neg,map_one]
    congr 1
  · change (linear 0 (3:R)).map reduction=_
    rw [map_linear,map_zero,map_ofNat]

private theorem two_inverse : ∃ h : R, 2*h=1 ∧ reduction h=925 := by
  apply lift_inverse
  rw [map_ofNat]
  decide +kernel

private def half : R := Classical.choose two_inverse

private theorem half_mul : 2*half=1 := (Classical.choose_spec two_inverse).1
private theorem half_mod : reduction half=925 := (Classical.choose_spec two_inverse).2

private theorem half_rat : rational half=1/2 := by
  have H := congrArg rational half_mul
  simp only [map_mul,map_ofNat,map_one] at H
  linarith

private theorem double_u : (quadratic 1 (-2:R)).map rational=doubleSeed.u := by
  rw [map_quadratic,map_one,map_neg,map_ofNat]
  change X^2+C (-2:ℚ)*X+C 1=(X-C 1)^2
  simp only [map_neg,map_ofNat,map_one]
  ring

private theorem double_v : (linear (277*half) (-(271*half))).map rational=doubleSeed.v := by
  rw [map_linear,map_neg,map_mul,map_mul,map_ofNat,map_ofNat,half_rat]
  change C ((277:ℚ)*(1/2))+C (-(271*(1/2)))*X=C (277/2)-C (271/2)*X
  rw [show (277:ℚ)*(1/2)=277/2 by ring,show (271:ℚ)*(1/2)=271/2 by ring,map_neg]
  ring

def integralDouble : IntegralChart where
  u := quadratic 1 (-2)
  v := linear (277*half) (-(271*half))
  monic := quadratic_monic ..
  v_small := by rw [quadratic_degree]; exact linear_small ..
  valid := lift_chart_valid doubleSeed (quadratic_monic ..) double_u double_v

theorem integralDouble_eq : integralDouble.exact=doubleSeed := exact_eq _ _ double_u double_v

theorem integralDouble_data : integralDouble.u.natDegree=2 ∧
    integralDouble.u.map reduction=quadratic 1 1847 ∧
    integralDouble.v.map reduction=linear 1063 789 := by
  refine ⟨quadratic_degree ..,?_,?_⟩
  · change (quadratic 1 (-2:R)).map reduction=_
    rw [map_quadratic,map_one,map_neg,map_ofNat]
    congr 1
  · change (linear (277*half) (-(271*half))).map reduction=_
    rw [map_linear,map_neg,map_mul,map_mul,map_ofNat,map_ofNat,half_mod]
    exact congrArg₂ linear (by decide +kernel) (by decide +kernel)

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor
