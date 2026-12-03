import MagicSquareResearch.MixedDyadicDivisorsFactors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Regularized values of x-z on the four reduced dyadic representatives. -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
open scoped Classical
noncomputable section

variable {E : Type*} [Field E] [CharZero E]

def slope (z : E) := 5*z^4-64*z^3+378*z^2+160*z+1

/-- (g(x)-g(z))/(x-z), including the derivative at x=z. -/
def cofactor (z x : E) :=
  x^4+x^3*z+x^2*z^2+x*z^3+z^4-16*(x^3+x^2*z+x*z^2+z^3)+
    126*(x^2+x*z+z^2)+80*(x+z)+1

omit [CharZero E] in
theorem cofactor_identity (z x : E) : curve x-curve z=(x-z)*cofactor z x := by
  unfold curve quartic cofactor; ring

omit [CharZero E] in
theorem cofactor_diagonal (z : E) : cofactor z z=slope z := by unfold cofactor slope; ring

theorem simple_branch {z : E} (Z : curve z=0) : slope z≠0 := by
  intro H
  unfold curve quartic at Z
  unfold slope at H
  have B : (-153791961292800:E)=0 := by
    linear_combination
      (49477681269526725+118893755653662375*z-20117953049990625*z^2+1570900813453125*z^3)*Z+
      (-153791961292800-24870967462678725*z-39620101818525975*z^2+5028967130608125*z^3-314180162690625*z^4)*H
  norm_num at B

/-- At the branch, (x-z)/y² is represented by 1/cofactor(z,x).
Its specialization and g'(z) differ by an explicit nonzero square. -/
theorem branch_regularization {z x y : E} (Z : curve z=0) (Y : y^2=curve x) (nz : y≠0) :
    (x-z)/y^2=(cofactor z x)⁻¹ ∧
    (cofactor z z)⁻¹=slope z*((slope z)⁻¹)^2 := by
  have K : (x-z)*cofactor z x=y^2 := by rw [←cofactor_identity,Z,sub_zero,Y]
  have B : cofactor z x≠0 := by
    intro h; rw [h,mul_zero] at K; exact (pow_ne_zero 2 nz) K.symm
  constructor
  · field_simp [nz,B]; linear_combination K
  · rw [cofactor_diagonal]; field_simp [simple_branch Z]

omit [CharZero E] in
/-- At infinity use t=x²/y and w=1/x. The rational function on the
right is regular at w=0 and specializes to one. -/
theorem infinity_regularization {x y : E} (θ : E) (Y : y^2=curve x) (nx : x≠0) (ny : y≠0) :
    (x^2/y)^2*(x-θ)=(1-θ*x⁻¹)/(1-16*x⁻¹+126*x⁻¹^2+80*x⁻¹^3+x⁻¹^4) ∧
    (1-θ*(0:E))/(1-16*(0:E)+126*(0:E)^2+80*(0:E)^3+(0:E)^4)=1 := by
  constructor
  · have D : quartic x≠0 := fun h => (pow_ne_zero 2 ny) (by simpa [curve,h] using Y)
    have E₀ : (1-16*x⁻¹+126*x⁻¹^2+80*x⁻¹^3+x⁻¹^4)*x^4=quartic x := by
      unfold quartic; field_simp
    have nd : 1-16*x⁻¹+126*x⁻¹^2+80*x⁻¹^3+x⁻¹^4≠0 := by
      intro h; rw [h,zero_mul] at E₀; exact D E₀.symm
    rw [div_pow,div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero 2 ny) nd,Y]
    unfold curve quartic
    field_simp
  · norm_num

/-- Actual evaluation at an ordinary point, regularized at its own branch root. -/
def value (z x : E) := if x=z then slope z else x-z

omit [CharZero E] in
theorem zero_values {θ : E} (D : quartic θ=0) : value (0:E) 0=1 ∧ value θ 0= -θ := by
  have nz : θ≠0 := by rintro rfl; norm_num [quartic] at D
  simp [value,slope,Ne.symm nz]

theorem minus124_values {z : E} (Z : curve z=0) :
    value z (-124)= -124-z ∧ (-124:E)-z≠0 := by
  have ne : (-124:E)≠z := by rintro rfl; norm_num [curve,quartic] at Z
  exact ⟨if_neg ne,sub_ne_zero.mpr ne⟩

omit [CharZero E] in
private theorem quad_product {a b x : E} (root : x^2+a*x+b=0) (z : E) :
    (x-z)*((-a-x)-z)=z^2+a*z+b := by linear_combination -root

/-- No branch root meets u: the norm of the remainder of g is nonzero. -/
theorem u_off_branch {z : E} (Z : curve z=0) : z^2-30*z-23≠0 := by
  intro U
  have R : 537248*z+401856=0 := by
    unfold curve quartic at Z
    linear_combination Z-(z^3+14*z^2+569*z+17472)*U
  have bad : (236297216:E)=0 := by
    linear_combination (537248*z+401856-16921152)*R-288635413504*U
  norm_num at bad

theorem quadratic_values {x z : E} (U : x^2-30*x-23=0) (Z : curve z=0) :
    x≠30-x ∧ (30-x)^2-30*(30-x)-23=0 ∧
    value z x*value z (30-x)=z^2-30*z-23 := by
  have sep : x≠30-x := by
    intro h
    have eq : (992:E)=0 := by linear_combination (2*x-30)*h-4*U
    norm_num at eq
  have U' : (30-x)^2-30*(30-x)-23=0 := by linear_combination U
  have H : x≠z := by rintro rfl; exact u_off_branch Z U
  have H' : 30-x≠z := fun h => u_off_branch Z (h ▸ U')
  refine ⟨sep,U',?_⟩
  rw [value,if_neg H,value,if_neg H']
  linear_combination -U

variable [Algebra Q E]

omit [CharZero E] in
private theorem at_quad (a b : Q) (z : E) :
    aeval z (quad a b)=z^2+algebraMap Q E a*z+algebraMap Q E b := by simp [quad,add_assoc]

abbrev liftCoeff (o : O) : E := algebraMap Q E (PadicInt.Coe.ringHom o)

omit [CharZero E] in
theorem Factors.at_product (f : Factors) (z : E) :
    aeval z f.F*aeval z f.G=quartic z := by
  simpa [quartic,map_ofNat] using congrArg (aeval z : Q[X] →ₐ[Q] E) f.product

omit [CharZero E] in
private theorem Factors.at_slope (f : Factors) {z : E} (Fz : aeval z f.F=0) :
    slope z=z*(2*z+liftCoeff f.a)*aeval z f.G := by
  have eq : curve (X:Q[X])=X*(f.F*f.G) := by rw [f.product]; rfl
  have der : aeval z (derivative (curve (X:Q[X])))=slope z := by
    simp [curve,quartic,slope,derivative_mul,derivative_pow,map_ofNat]; ring
  have df : aeval z f.F.derivative=2*z+liftCoeff f.a := by
    simp [Factors.F,quad,derivative_mul,derivative_pow,map_ofNat,liftCoeff]
  have e := congrArg (fun p : Q[X] => aeval z p.derivative) eq
  simpa only [derivative_mul,derivative_X,map_add,map_mul,map_one,aeval_X,Fz,df,
    zero_mul,mul_zero,one_mul,add_zero,zero_add,der,mul_assoc] using e

theorem Factors.own_values (f : Factors) {z : E} (Fz : aeval z f.F=0) :
    let peer := -liftCoeff f.a-z
    aeval peer f.F=0 ∧ peer≠z ∧ aeval z f.G≠0 ∧
      value z z*value z peer=(-z*aeval z f.G)*(2*z+liftCoeff f.a)^2 := by
  let a : E := liftCoeff f.a
  have R : z^2+a*z+liftCoeff f.b=0 := by simpa only [Factors.F,at_quad] using Fz
  have B : curve z=0 := by rw [curve,←f.at_product,Fz,zero_mul,mul_zero]
  have S := f.at_slope Fz
  have nons := simple_branch B
  rw [S] at nons
  have n : 2*z+a≠0 := fun h => nons (by change z*(2*z+a)*_=0; rw [h,mul_zero,zero_mul])
  have other : aeval z f.G≠0 := fun h => nons (by rw [h,mul_zero])
  have distinct : -a-z≠z := fun h => n (by linear_combination -h)
  refine ⟨?_,distinct,other,?_⟩
  · rw [Factors.F,at_quad]; change (-a-z)^2+a*(-a-z)+liftCoeff f.b=0
    linear_combination R
  · have vz : value z z=slope z := if_pos rfl
    have vo : value z (-a-z)=(-a-z)-z := if_neg distinct
    change value z z*value z (-a-z)=_
    rw [vz,vo,S]
    dsimp [a]; ring

omit [CharZero E] in
theorem Factors.other_values (f : Factors) {x z : E} (Fx : aeval x f.F=0) (Fz : aeval z f.F≠0) :
    value z x*value z (-liftCoeff f.a-x)=aeval z f.F := by
  let a : E := liftCoeff f.a
  let b : E := liftCoeff f.b
  have R : x^2+a*x+b=0 := by simpa only [Factors.F,at_quad] using Fx
  have V : aeval z f.F=z^2+a*z+b := at_quad _ _ _
  have P := quad_product R z
  have nz : (x-z)*((-a-x)-z)≠0 := by rwa [P,←V]
  rw [value,if_neg (sub_ne_zero.mp (left_ne_zero_of_mul nz)),value,
    if_neg (sub_ne_zero.mp (right_ne_zero_of_mul nz)),V]
  exact P

omit [CharZero E] in
/-- Concrete geometric support exists after base change to an algebraically closed field. -/
theorem quadratic_support [IsAlgClosed E] : ∃ x : E, aeval x u=0 :=
  IsAlgClosed.exists_aeval_eq_zero E u (by rw [show u.degree=2 from (quad_monic_degree _ _).2]; decide)

omit [CharZero E] in
theorem Factors.support [IsAlgClosed E] (f : Factors) : ∃ x : E, aeval x f.F=0 :=
  IsAlgClosed.exists_aeval_eq_zero E f.F (by rw [show f.F.degree=2 from (quad_monic_degree _ _).2]; decide)

omit [CharZero E] [Algebra Q E] in
/-- The ordinary evaluation descends by the resultant even when the support does not split. -/
theorem quad_resultant (a b z : E) :
    (quad a b).resultant (X-C z) 2 1=z^2+a*z+b := by
  have N : (quad a b).natDegree ≤ 2 := by unfold quad; compute_degree
  rw [resultant_X_sub_C_right _ _ _ N]
  simp [quad,add_assoc]

theorem supported_quadratic [IsAlgClosed E] :
    ∃ V : Q[X], Mumford u V ∧ ∃ x y : E, x≠y ∧ aeval x u=0 ∧ aeval y u=0 ∧
      (aeval x V)^2=curve x ∧ (aeval y V)^2=curve y ∧
      ∀ z : E, curve z=0 → value z x*value z y=z^2-30*z-23 := by
  obtain ⟨k,s,_,_,_,M⟩ := quadratic_divisor
  obtain ⟨x,H⟩ := quadratic_support (E:=E)
  have U : x^2-30*x-23=0 := by
    simpa [u,quad,map_ofNat,sub_eq_add_neg,add_assoc] using H
  have W := quadratic_values U (z:=0) (by simp [curve])
  have Y : aeval (30-x) u=0 := by
    simpa [u,quad,map_ofNat,sub_eq_add_neg,add_assoc] using W.2.1
  exact ⟨_,M,x,30-x,W.1,H,Y,point_of_mumford M H,point_of_mumford M Y,
    fun _ Z => (quadratic_values U Z).2.2⟩

#print axioms supported_quadratic
#print axioms quad_resultant
#print axioms quadratic_values
#print axioms Factors.own_values
#print axioms Factors.other_values
#print axioms branch_regularization
#print axioms infinity_regularization
end
end MagicSquareCenter.MixedDyadicDivisors
