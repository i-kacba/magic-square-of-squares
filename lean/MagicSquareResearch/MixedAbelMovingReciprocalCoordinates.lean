import MagicSquareResearch.MixedAbelGlobalDiskCoordinates
import MagicSquareResearch.MixedAbelDiskDivisorInfinity
import MagicSquareResearch.MixedAbelCenteredRegular

/-! The inverse abscissa and the affine differential on the punctured reciprocal disk. -/
namespace MagicSquareCenter.MixedAbelMovingReciprocal
open MixedAbelGlobalDisk MixedAbelDiskDivisor MixedAbelPolar MixedChabautyDisk
open MixedAbelSpecialization (modelPolynomial)
open Polynomial hiding factor
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
variable {K : Type*} [Field K] [CharZero K]
local notation "T" => (PowerSeries.X : K⟦X⟧)

theorem centered_reciprocal_value (S : InfinityChart) {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x)
    (hx : 7∣x.den) (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3) :
    (centeredSeries q hq (includeSeries S.v)).constantCoeff=(x:Q₇)⁻¹ := by
  obtain ⟨a,p,ha,hp,_,_,I⟩ := reciprocal_point_factor curve hx S.v S.v0 S.equation
  have pq : p=q := Subtype.ext (hp.trans eq.symm)
  subst p
  have mem : includeSeries (S.v-PowerSeries.C a) ∈ localPointIdeal S.v PowerSeries.X a q :=
    Ideal.subset_span (by simp)
  rw [I,scalarIdeal,Ideal.mem_span_singleton] at mem
  obtain ⟨h,H⟩ := mem
  have E := congrArg (fun z : Disk => (centeredSeries q hq z).constantCoeff) H
  simp only [map_sub,map_mul,centeredSeries_factor,sub_self,map_zero,add_zero,PowerSeries.constantCoeff_X,zero_mul] at E
  have C : centeredSeries q hq (includeSeries (PowerSeries.C a))=PowerSeries.C (a:Q₇) := by
    rw [centeredSeries_apply,show MixedAbelDiskPole.shift q hq (PowerSeries.C a)=PowerSeries.C a from
      (MixedAbelDiskPole.shift q hq).commutes a,PowerSeries.map_C]; rfl
  rw [C,PowerSeries.constantCoeff_C] at E
  exact (sub_eq_zero.mp E).trans ha

omit [CharZero K] in
theorem affine_equation (V z x : K⟦X⟧) (unit : V*x=1)
    (E : z^2=aeval V (infinityPolynomial K)) :
    (z*x^3)^2=aeval x (modelPolynomial K) := by
  simp only [infinityPolynomial,modelPolynomial,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,
    aeval_X] at E ⊢
  linear_combination x^6*E +
    (x^5-16*x^4*(V*x+1)+126*x^3*((V*x)^2+V*x+1)+80*x^2*((V*x)^3+(V*x)^2+V*x+1)+
      x*((V*x)^4+(V*x)^3+(V*x)^2+V*x+1))*unit

omit [CharZero K] in
theorem affine_differential (V z x w : K⟦X⟧) (a b : K) (unit : V*x=1)
    (hw : w*(2*z)=(PowerSeries.C (-b)+PowerSeries.C (-a)*V)*PowerSeries.derivative K V) :
    w*(2*(z*x^3))=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x := by
  have D := congrArg (PowerSeries.derivative K) unit
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at D
  have dx : PowerSeries.derivative K x= -x^2*PowerSeries.derivative K V := by
    linear_combination x*D - PowerSeries.derivative K x*unit
  rw [dx]
  simp only [map_neg] at hw
  linear_combination x^3*hw-PowerSeries.C a*x^2*PowerSeries.derivative K V*unit

/-- At a moving point V is a unit. The nonzero ordinate forces a linear
term in V, and multiplying by its inverse transfers the parameter to x. -/
theorem affine_parameter_unit (V z : K⟦X⟧) (c b : K) (cn : c≠0) (bn : b≠0)
    (vc : V.constantCoeff=c⁻¹) (Z : z=PowerSeries.C b+T)
    (E : z^2=aeval V (infinityPolynomial K)) :
    ∃ (x : K⟦X⟧) (u : K⟦X⟧ˣ), V*x=1 ∧ x.constantCoeff=c ∧ x=PowerSeries.C c+T*(u:K⟦X⟧) := by
  have VU : IsUnit V := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (vc ▸ inv_ne_zero cn))
  let x : K⟦X⟧ := ↑VU.unit⁻¹
  have VX : V*x=1 := by rw [←VU.unit_spec]; exact VU.unit.mul_inv
  have xc : x.constantCoeff=c := by
    have H := congrArg PowerSeries.constantCoeff VX
    rw [map_mul,map_one,vc] at H
    calc
      _ = c*(c⁻¹*x.constantCoeff) := by rw [←mul_assoc,mul_inv_cancel₀ cn,one_mul]
      _ = _ := by rw [H,mul_one]
  obtain ⟨_,_,u,U⟩ := nonzero_ordinate_parameter (infinityPolynomial K) vc bn (Z ▸ E)
  have CX : PowerSeries.C c * PowerSeries.C c⁻¹ = (1:K⟦X⟧) := by rw [←map_mul,mul_inv_cancel₀ cn,map_one]
  let a := -PowerSeries.C c*x*(u:K⟦X⟧)
  have au : IsUnit a := (((isUnit_iff_ne_zero.mpr cn).map PowerSeries.C).neg.mul VU.unit⁻¹.isUnit).mul u.isUnit
  refine ⟨x,au.unit,VX,xc,?_⟩
  rw [IsUnit.unit_spec]
  dsimp only [a]
  linear_combination -(PowerSeries.C c*x)*U + (PowerSeries.C c)*VX - x*CX

#print axioms centered_reciprocal_value
#print axioms affine_differential
#print axioms affine_parameter_unit
end
end MagicSquareCenter.MixedAbelMovingReciprocal
