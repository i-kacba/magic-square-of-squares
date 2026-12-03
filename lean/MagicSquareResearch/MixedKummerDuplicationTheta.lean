import MagicSquareResearch.MixedKummerDuplicationForms
import MagicSquareResearch.MixedKummerDuplicationComposition

/-! The origin, branch roots, and the full theta divisor under actual ideal-class doubling. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedKummerAddition MixedMordellWeil
noncomputable section

def agrees (G : AffinePicard) : Prop := ∃ k : ℚ, k≠0 ∧
  delta (coordinates (reducedChart G))=k • coordinates (reducedChart (2 • G))

theorem empty_coords : coordinates (reducedChart 0)=![0,0,0,1] := by
  have E := chart_of_class emptyChart_semi (by simp [emptyChart])
  rw [semiClass_of_u_eq_one emptyChart_semi rfl] at E
  rw [E]; simp [coordinates,emptyChart]

theorem agrees_zero : agrees 0 := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [smul_zero,one_smul,empty_coords,at_origin]

theorem eval_curve (x : ℚ) : curve.eval x=mixedModel x := by
  rw [curve_eval]
  rfl

theorem point_eq {A : Chart} (H : Semi A) {x : ℚ} (Z : A.u.eval x=0) :
    (A.v.eval x)^2=mixedModel x := by
  obtain ⟨q,D⟩ := H.2.2
  have P := congrArg (eval x) D
  rw [eval_sub,eval_pow,eval_mul,Z,zero_mul,eval_curve,sub_eq_zero] at P
  exact P.symm

theorem deriv_nz {x : ℚ} (z : mixedModel x=0) : derivative x≠0 := by
  have V : curve.derivative.eval x=derivative x := by
    simp [curve,poly,derivative_mul,derivative]; ring
  obtain ⟨a,b,E⟩ := curve_coprime_derivative
  have D := congrArg (eval x) E
  intro h; simp [eval_curve,V,z,h] at D

theorem diag_fourth {A : Chart} (H : Semi A) {x : ℚ} (U : A.u=(X-C x)^2) :
    let b := A.v.coeff 1
    (4*mixedModel x)*b^2=(derivative x)^2 ∧
      coordinates A=![1,2*x,x^2,fourth (2*x) (x^2) b] := by
  have d : A.u.natDegree=2 := by rw [U,natDegree_pow,natDegree_X_sub_C]
  have E : A.u=X^2+C (-2*x)*X+C (x^2) := by
    rw [U]; simp only [map_mul,map_neg,map_ofNat,map_pow]; ring
  have s : -A.u.coeff 1=2*x := by rw [E]; simp [-map_pow]
  have p : A.u.coeff 0=x^2 := by rw [E]; simp [-map_pow]
  obtain ⟨_,V⟩ := chart_relations H d
  rw [s,p] at V
  have M : rem1 (2*x) (x^2)=derivative x := by unfold rem1 derivative; ring
  rw [M] at V
  have Y := point_eq H (x:=x) (by simp [U])
  have L := eq_X_add_C_of_natDegree_le_one (p:=A.v) (by have := semi_natDegree H (by omega); omega)
  have atX : A.v.eval x=A.v.coeff 1*x+A.v.coeff 0 := by
    conv_lhs => rw [L]
    simp
  rw [atX] at Y
  constructor
  · rw [←Y,V]; ring
  · simp [coordinates,d,s,p]

theorem quad_of_unit {A : Chart} (H : Semi A) (V : IsUnit (A.v+A.v)) :
    composed A.u A.v A.u A.v=A.u^2 := by
  let d := commonFactor A.u A.v A.u A.v
  have D : d∣A.v+A.v := (normalize_dvd_iff).mpr (gcd_dvd_right _ _)
  have dn : gcd (gcd A.u A.u) (A.v+A.v)≠0 := by
    intro e
    exact V.ne_zero (zero_dvd_iff.mp (e ▸ gcd_dvd_right _ _))
  have dm : d.Monic := monic_normalize dn
  have du := dm.eq_one_of_isUnit (isUnit_of_dvd_unit D V)
  have F := composition_factorization (v₁:=A.v) (u₂:=A.u) (v₂:=A.v) H.1.ne_zero
  change A.u*A.u=d^2*_ at F
  simpa only [du,one_pow,one_mul,pow_two] using F.symm

theorem theta_double {G : AffinePicard} (deg : (reducedChart G).u.natDegree=1) : agrees G := by
  let A := reducedChart G
  let x := -A.u.coeff 0
  let y := A.v.coeff 0
  obtain ⟨_,H,cl⟩ := reducedChart_spec G
  change Semi A at H
  change semiClass A H=G at cl
  change A.u.natDegree=1 at deg
  have U : A.u=X-C x := by simpa [x] using H.1.eq_X_add_C deg
  have V : A.v=C y := by
    have d := semi_natDegree H (by omega)
    exact eq_C_of_natDegree_eq_zero (by omega)
  have Y := point_eq H (x:=x) (by simp [U])
  rw [V,eval_C] at Y
  have co : coordinates A=![0,1,x,x^2] := by simp [coordinates,deg,x]
  change ∃ k : ℚ, k≠0 ∧ delta (coordinates A)=k • coordinates (reducedChart (2 • G))
  rw [co,theta_values]
  by_cases z : y=0
  · have Z : mixedModel x=0 := by simpa [z] using Y.symm
    have va := valid_of_semi H (by omega) (by omega)
    have A0 : conjugate A=A := by
      change Chart.mk A.u (-A.v)=Chart.mk A.u A.v
      rw [V,z,map_zero,neg_zero]
    have zero := classOf_add_conjugate va
    rw [A0,←semiClass_of_valid H va,cl,←two_nsmul] at zero
    refine ⟨(derivative x)^2,pow_ne_zero 2 (deriv_nz Z),?_⟩
    rw [zero,empty_coords,Z]
    funext j; fin_cases j <;> simp
  · have vu : IsUnit (A.v+A.v) := by
      rw [V,←map_add]
      exact (isUnit_iff_ne_zero.mpr (by intro h; apply z; linarith : y+y≠0)).map C
    have D := quad_of_unit H vu
    have so := small_double H (by rw [D,natDegree_pow,deg])
    rw [D,U,cl] at so
    obtain ⟨_,HB,_⟩ := reducedChart_spec (2 • G)
    obtain ⟨tangent,out⟩ := diag_fourth HB so
    refine ⟨4*mixedModel x,mul_ne_zero (by norm_num) (Y ▸ pow_ne_zero 2 z),?_⟩
    rw [out]
    funext j; fin_cases j <;> simp [fourth] <;> linear_combination -tangent

#print axioms agrees_zero
#print axioms theta_double
end
end MagicSquareCenter.MixedKummerDuplication
