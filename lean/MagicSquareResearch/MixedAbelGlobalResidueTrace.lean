import MagicSquareResearch.MixedAbelGlobalResidue
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Local trace identities for the two-sheeted map to the rational line. -/
namespace MagicSquareCenter.MixedAbelGlobalResidue

open scoped LaurentSeries BigOperators Classical
open Polynomial

noncomputable section

variable {K : Type*} [Field K]

section CharacteristicZero
variable [CharZero K]

/-- The coefficient of dX represented by (r₀+r₁y)A/(2y) in the basis 1,y. -/
def quadraticCoefficient (g r₀ r₁ A : K) : QuadraticAlgebra K g 0 :=
  ⟨r₁*A/2,r₀*A/(2*g)⟩

theorem quadratic_trace (g r₀ r₁ A : K) :
    QuadraticAlgebra.trace (quadraticCoefficient g r₀ r₁ A)=r₁*A := by
  rw [QuadraticAlgebra.trace_def]
  simp only [quadraticCoefficient,zero_mul,add_zero]
  ring

theorem quadratic_coefficient_eq (g r₀ r₁ A : K) (hg : g≠0) :
    (QuadraticAlgebra.omega:QuadraticAlgebra K g 0) *
        algebraMap K _ 2 * quadraticCoefficient g r₀ r₁ A =
      ⟨r₀*A,r₁*A⟩ := by
  simp only [quadraticCoefficient,QuadraticAlgebra.omega_mul_algebraMap_mul_mk,zero_mul,mul_zero,add_zero]
  congr 1 <;> field_simp [hg]

def sheet (r₀ r₁ A y : K⸨X⸩) : K⸨X⸩ :=
  (r₀+r₁*y)*A/(2*y)

private theorem two_ne_zero_laurent : (2:K⸨X⸩)≠0 := by
  simpa only [map_ofNat] using
    (map_ne_zero (algebraMap K K⸨X⸩)).2 (show (2:K)≠0 by norm_num)

theorem sheet_trace {y : K⸨X⸩} (hy : y≠0) (r₀ r₁ A : K⸨X⸩) :
    sheet r₀ r₁ A y+sheet r₀ r₁ A (-y)=r₁*A := by
  unfold sheet
  field_simp [hy,two_ne_zero_laurent (K:=K)]
  ring

theorem unramified_finite_trace (x : K) (r₀ r₁ A : RatFunc K)
    {y : K⸨X⸩} (hy : y≠0) :
    residue (sheet (finite x r₀) (finite x r₁) (finite x A) y) +
      residue (sheet (finite x r₀) (finite x r₁) (finite x A) (-y)) =
        resFinite x (r₁*A) := by
  rw [←map_add,sheet_trace hy]
  change residue (finite x r₁*finite x A)=residue (finite x (r₁*A))
  exact congrArg (fun z : K⸨X⸩ => residue z) ((finite x).map_mul r₁ A).symm

end CharacteristicZero

private def double : ℤ →+ ℤ where
  toFun n := 2*n
  map_zero' := by simp
  map_add' a b := by ring

private theorem double_inj : Function.Injective double := by
  intro i j h
  change 2*i=2*j at h
  omega

private theorem double_le (i j : ℤ) : double i≤double j ↔ i≤j := by
  change 2*i≤2*j ↔ i≤j
  omega

/-- Substitution of T² for T in the whole Laurent field, including poles. -/
def squareSubst : K⸨X⸩ →ₐ[K] K⸨X⸩ where
  toRingHom := HahnSeries.embDomainRingHom double double_inj double_le
  commutes' a := by
    change HahnSeries.embDomainRingHom double double_inj double_le (algebraMap K K⸨X⸩ a)=_
    simp only [scalar_eq]
    exact HahnSeries.embDomainRingHom_C

private def doubleOrder : ℤ ↪o ℤ := ⟨⟨double,double_inj⟩,double_le _ _⟩

theorem squareSubst_coeff (F : K⸨X⸩) (n : ℤ) :
    (squareSubst F).coeff (2*n)=F.coeff n := by
  change (HahnSeries.embDomain doubleOrder F).coeff (doubleOrder n)=F.coeff n
  exact HahnSeries.embDomain_coeff

theorem squareSubst_coeff_odd (F : K⸨X⸩) (n : ℤ) :
    (squareSubst F).coeff (2*n+1)=0 := by
  change (HahnSeries.embDomain doubleOrder F).coeff (2*n+1)=0
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨i,hi⟩
  change 2*i=2*n+1 at hi
  omega

theorem squareSubst_T : squareSubst (T:K⸨X⸩)=T^2 := by
  change HahnSeries.embDomain doubleOrder (HahnSeries.single (1:ℤ) (1:K))=
    (HahnSeries.single (1:ℤ) (1:K))^2
  rw [HahnSeries.embDomain_single,←RatFunc.single_one_eq_pow 2]
  rfl

private theorem T_nonzero : (T:K⸨X⸩)≠0 := by simp

private theorem power_T_squared : (T:K⸨X⸩)^2=HahnSeries.single (2:ℤ) 1 :=
  (RatFunc.single_one_eq_pow 2).symm

private theorem inv_power_T_cubed : ((T:K⸨X⸩)^3)⁻¹=HahnSeries.single (-3:ℤ) 1 := by
  change ((HahnSeries.single (1:ℤ) (1:K))^3)⁻¹=_
  rw [←RatFunc.single_one_eq_pow 3,HahnSeries.inv_single,inv_one]
  rfl

/-- The monomial derivative also applies to the pole at infinity. -/
theorem derivative_monomial (n : ℤ) (c : K) :
    LaurentSeries.derivative K (HahnSeries.single n c)=HahnSeries.single (n-1) ((n:K)*c) := by
  rw [LaurentSeries.derivative_apply,LaurentSeries.hasseDeriv_single,Ring.choose_one_right]
  simp only [Int.natCast_one,zsmul_eq_mul]

theorem derivative_ramified_parameters :
    LaurentSeries.derivative K (HahnSeries.single (2:ℤ) (1:K))=HahnSeries.single (1:ℤ) 2 ∧
    LaurentSeries.derivative K (HahnSeries.single (-2:ℤ) (1:K))=HahnSeries.single (-3:ℤ) (-2) := by
  constructor <;> norm_num [derivative_monomial]

variable [CharZero K]

/-- Ramification at a finite branch point in x=c+T², y=T U(T²).
The r₀ term is even and the factor of two from dx cancels the 2 in 2y. -/
theorem ramified_finite_trace (c : K) (r₀ r₁ A : RatFunc K) {U : K⸨X⸩} (hU : U≠0) :
    residue (sheet (squareSubst (finite c r₀)) (squareSubst (finite c r₁))
      (squareSubst (finite c A)) (T*squareSubst U) * (2*T))=resFinite c (r₁*A) := by
  have H := (map_ne_zero (squareSubst (K:=K))).2 hU
  have Q : sheet (squareSubst (finite c r₀)) (squareSubst (finite c r₁))
      (squareSubst (finite c A)) (T*squareSubst U) * (2*T)=
        squareSubst (finite c r₀*finite c A/U)+T*squareSubst (finite c (r₁*A)) := by
    simp only [sheet,map_mul,map_div₀]
    field_simp [T_nonzero,H,two_ne_zero_laurent (K:=K)]
  rw [Q,map_add]
  change (squareSubst (finite c r₀*finite c A/U)).coeff (-1)+
    (HahnSeries.single (1:ℤ) (1:K)*squareSubst (finite c (r₁*A))).coeff (-1)=_
  rw [HahnSeries.coeff_single_mul,one_mul]
  rw [show (-1:ℤ)=2*(-1)+1 by decide,squareSubst_coeff_odd]
  change 0+(squareSubst (finite c (r₁*A))).coeff (2*(-1))=_
  rw [zero_add,squareSubst_coeff,resFinite_apply]

/-- Ramification above infinity in x=T⁻², y=T⁻⁵ U(T²).
The derivative of x is -2T⁻³, so the surviving coefficient carries a minus sign. -/
theorem ramified_infinity_trace (r₀ r₁ A : RatFunc K) {U : K⸨X⸩} (hU : U≠0) :
    residue (sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
      (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) * (-2/T^3))=
        resInfinity (r₁*A) := by
  have H := (map_ne_zero (squareSubst (K:=K))).2 hU
  have Q : sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
      (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) * (-2/T^3)=
        -(T^2*squareSubst (infinity r₀*infinity A/U))-
          (T^3)⁻¹*squareSubst (infinity (r₁*A)) := by
    simp only [sheet,map_mul,map_div₀]
    field_simp [T_nonzero,H,two_ne_zero_laurent (K:=K)]
    ring
  rw [Q,map_sub,map_neg,power_T_squared,inv_power_T_cubed,residue_apply,residue_apply,
    HahnSeries.coeff_single_mul,HahnSeries.coeff_single_mul,one_mul,one_mul]
  rw [show (-1:ℤ)-2=2*(-2)+1 by decide,squareSubst_coeff_odd,neg_zero,zero_sub]
  change -(squareSubst (infinity (r₁*A))).coeff (2*1)=_
  rw [squareSubst_coeff,resInfinity_apply]

/-- A fibre's sum in the indicated Laurent coordinates. -/
def fibreResidue (r₀ r₁ A : RatFunc K) (c : K) (ramified : Bool) (y : K⸨X⸩) : K :=
  if ramified then
    residue (sheet (squareSubst (finite c r₀)) (squareSubst (finite c r₁))
      (squareSubst (finite c A)) (T*squareSubst y)*(2*T))
  else
    residue (sheet (finite c r₀) (finite c r₁) (finite c A) y) +
      residue (sheet (finite c r₀) (finite c r₁) (finite c A) (-y))

theorem fibre_residue_trace (r₀ r₁ A : RatFunc K) (c : K) (ramified : Bool)
    {y : K⸨X⸩} (hy : y≠0) : fibreResidue r₀ r₁ A c ramified y=resFinite c (r₁*A) := by
  cases ramified
  · exact unramified_finite_trace c r₀ r₁ A hy
  · exact ramified_finite_trace c r₀ r₁ A hy

#print axioms quadratic_trace
#print axioms quadratic_coefficient_eq
#print axioms unramified_finite_trace
#print axioms ramified_finite_trace
#print axioms ramified_infinity_trace

end
end MagicSquareCenter.MixedAbelGlobalResidue
