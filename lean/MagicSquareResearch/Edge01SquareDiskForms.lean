import MagicSquareResearch.Edge01SquareDiskPeriods
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The integral forms dx/(2y) and x dx/(2y) in the two ordinary disks. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

open scoped PowerSeries Polynomial
noncomputable section

def curvePolynomial (R : Type*) [CommRing R] : R[X] :=
  3*Polynomial.X*(21-20*Polynomial.X^2)*(80-77*Polynomial.X^2)

/-- An integral ordinary chart, valid over any ring in which twice the
chosen ordinate is invertible. The parameter is x-1. -/
theorem ordinary_forms {R : Type*} [CommRing R] (s : R)
    (value : s^2=9) (unit : IsUnit (2*s)) :
    ∃ Y A B : R⟦X⟧, Y.constantCoeff=s ∧
      Y^2=Polynomial.aeval (1+(PowerSeries.X:R⟦X⟧)) (curvePolynomial R) ∧
      A*(2*Y)=1 ∧ B=(1+PowerSeries.X)*A ∧
      A.constantCoeff=B.constantCoeff ∧ IsUnit A.constantCoeff := by
  let T : R⟦X⟧ := PowerSeries.X
  let S := Polynomial.aeval (1+T) (curvePolynomial R)
  have S0 : S.constantCoeff=9 := by
    simp only [S,T,curvePolynomial,map_mul,map_sub,map_pow,map_ofNat,Polynomial.aeval_X,
      map_add,map_one,PowerSeries.constantCoeff_X,add_zero,one_pow,mul_one]
    ring
  let F : R[X] := Polynomial.X^2+Polynomial.C (2*s)*Polynomial.X
  let G : R⟦X⟧ := F
  have G0 : G.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (F:R⟦X⟧)=0
    rw [Polynomial.coeff_coe]
    simp [F,Polynomial.coeff_X_pow]
  have G1 : IsUnit (G.coeff 1) := by
    change IsUnit (PowerSeries.coeff 1 (F:R⟦X⟧))
    rw [Polynomial.coeff_coe]
    simpa [F,Polynomial.coeff_X_pow] using unit
  let I := G.substInvOfIsUnit G1
  let M := S-PowerSeries.C (s^2)
  have M0 : M.constantCoeff=0 := by simp [M,S0,value]
  have I0 : I.constantCoeff=0 := by simp [I]
  let Z : R⟦X⟧ := I.subst M
  have Z0 : Z.constantCoeff=0 := PowerSeries.constantCoeff_subst_eq_zero M0 _ I0
  have Has := PowerSeries.HasSubst.of_constantCoeff_zero Z0
  have E : G.subst Z=M := by
    change G.subst (I.subst M)=M
    rw [←PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero I0)
      (.of_constantCoeff_zero M0),G.subst_substInvOfIsUnit_right G0 G1,
      PowerSeries.subst_X (.of_constantCoeff_zero M0)]
  have H : Polynomial.aeval Z F=M := by
    rw [←PowerSeries.subst_coe Has]
    exact E
  have Cmap (x : R) : algebraMap R (R⟦X⟧) x=PowerSeries.C x := by
    change PowerSeries.C (algebraMap R R x)=_
    simp only [Algebra.algebraMap_self,RingHom.id_apply]
  have Zcurve : Z^2+PowerSeries.C (2*s)*Z=M := by
    simpa only [F,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,Cmap] using H
  let Y := PowerSeries.C s+Z
  have Y0 : Y.constantCoeff=s := by
    change (PowerSeries.C s+Z).constantCoeff=s
    rw [map_add,PowerSeries.constantCoeff_C,Z0,add_zero]
  have Ycurve : Y^2=S := by
    change (PowerSeries.C s+Z)^2=S
    change Z^2+PowerSeries.C (2*s)*Z=S-PowerSeries.C (s^2) at Zcurve
    simp only [map_mul,map_ofNat,map_pow] at Zcurve
    linear_combination Zcurve
  let A := PowerSeries.invOfUnit (2*Y) unit.unit
  have Ainv : A*(2*Y)=1 := by
    apply PowerSeries.invOfUnit_mul
    rw [map_mul,map_ofNat,Y0,unit.unit_spec]
  let B := (1+T)*A
  have B0 : B.constantCoeff=A.constantCoeff := by simp [B,T]
  have u : IsUnit A.constantCoeff := by
    have H := congrArg (PowerSeries.constantCoeff (R:=R)) Ainv
    have h : A.constantCoeff*(2*s)=1 := by simpa only [map_mul,map_ofNat,map_one,Y0] using H
    exact IsUnit.of_mul_eq_one _ h
  exact ⟨Y,A,B,Y0,Ycurve,Ainv,rfl,B0.symm,u⟩

#print axioms ordinary_forms

end
end MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

