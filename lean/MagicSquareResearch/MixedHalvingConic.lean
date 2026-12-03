import MagicSquareResearch.MixedHalvingConicPolynomial
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The two coordinates of the Laurent representative in the conic algebra. -/
namespace MagicSquareCenter.MixedHalvingConic

open Polynomial
open MixedQuarticOrder (K theta)
open MixedKummerReal (curve)
noncomputable section

def w (b : ℚ) : ℚ[X] := X+C b
def u (b c : ℚ) : ℚ[X] := w b^2-C c

abbrev Conic (b c : ℚ) := QuadraticAlgebra ℚ[X] (u b c) 0

def base (b c : ℚ) : ℚ[X] →+* Conic b c := algebraMap _ _
def rationals (b c : ℚ) : ℚ →+* Conic b c := (base b c).comp C
def tPlus (b c : ℚ) : Conic b c := ⟨w b,1⟩
def tMinus (b c : ℚ) : Conic b c := ⟨w b,-1⟩

private theorem t_mul (b c : ℚ) : tPlus b c*tMinus b c=base b c (C c) := by
  apply QuadraticAlgebra.ext
  · change w b*w b+u b c*1*(-1)=C c
    unfold u
    ring
  · change w b*(-1)+1*w b+(0:ℚ[X])*1*(-1)=0
    ring

private theorem t_add (b c : ℚ) :
    tPlus b c+tMinus b c=rationals b c 2*(base b c X+rationals b c b) := by
  apply QuadraticAlgebra.ext
  · change w b+w b=C (2:ℚ)*(X+C b)+u b c*0*(0+0)
    simp [w,map_ofNat]; ring
  · change (1:ℚ[X])+(-1)=C (2:ℚ)*(0+0)+0*(X+C b)+0*0*(0+0)
    simp

private theorem eval_base (b c : ℚ) (P : ℚ[X]) :
    P.eval₂ (rationals b c) (base b c X)=base b c P := by
  rw [rationals,←Polynomial.hom_eval₂,eval₂_C_X]

private theorem star_eval (b c : ℚ) (P : ℚ[X]) :
    star (P.eval₂ (rationals b c) (tPlus b c))=P.eval₂ (rationals b c) (tMinus b c) := by
  change (starRingEnd (Conic b c)) _=_
  rw [Polynomial.hom_eval₂]
  have F : (starRingEnd (Conic b c)).comp (rationals b c)=rationals b c := by
    apply RingHom.ext
    intro x
    change star (base b c (C x))=base b c (C x)
    apply QuadraticAlgebra.ext <;> simp [base,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  have T : (starRingEnd (Conic b c)) (tPlus b c)=tMinus b c := by
    rw [starRingEnd_apply]
    apply QuadraticAlgebra.ext <;> simp [tPlus,tMinus]
  rw [F,T]

private theorem eval_norm {b c r₀ : ℚ} {r : K} (h₀ : r₀^2=b^2-c)
    (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c) :
    QuadraticAlgebra.norm ((branchPolynomial b r₀ r).eval₂ (rationals b c) (tPlus b c))=
      C (numeratorConstant b r₀ r)*curve ℚ := by
  apply QuadraticAlgebra.algebraMap_injective (R:=ℚ[X]) (a:=u b c) (b:=0)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,star_eval]
  have H := branchPolynomial_pair (rationals b c) h₀ hθ
    (x:=base b c X) (p:=tPlus b c) (q:=tMinus b c) (t_mul b c) (t_add b c)
  rw [eval_base] at H
  exact H.trans (map_mul (base b c) _ _).symm

/-- The conjugate parameter divided by c is the inverse whenever c is nonzero. -/
def invT (b c : ℚ) : Conic b c := rationals b c c⁻¹*tMinus b c

theorem t_mul_invT (b : ℚ) {c : ℚ} (cn : c≠0) : tPlus b c*invT b c=1 := by
  rw [invT,mul_left_comm,t_mul]
  change rationals b c c⁻¹*rationals b c c=1
  rw [←map_mul,inv_mul_cancel₀ cn,map_one]

/-- The Laurent representative L(t)/t², written using the explicit inverse. -/
def scaled (b c : ℚ) (L : ℚ[X]) : Conic b c :=
  L.eval₂ (rationals b c) (tPlus b c)*(invT b c)^2

def realPart (b c : ℚ) (L : ℚ[X]) : ℚ[X] :=
  w b^3+C 3*w b*u b c+C (L.coeff 4)*(w b^2+u b c)+C (L.coeff 3)*w b+C (L.coeff 2)+
    C (L.coeff 1)*C c⁻¹*w b+C (L.coeff 0)*(C c⁻¹)^2*(w b^2+u b c)

def imagPart (b c : ℚ) (L : ℚ[X]) : ℚ[X] :=
  C 3*w b^2+u b c+C (L.coeff 4)*C 2*w b+C (L.coeff 3)-
    C (L.coeff 1)*C c⁻¹-C (L.coeff 0)*(C c⁻¹)^2*C 2*w b

private theorem eval_monic_five {F : Type*} [CommRing F] (f : ℚ →+* F) {L : ℚ[X]}
    (hm : L.Monic) (deg : L.natDegree=5) (t : F) :
    L.eval₂ f t=t^5+f (L.coeff 4)*t^4+f (L.coeff 3)*t^3+
      f (L.coeff 2)*t^2+f (L.coeff 1)*t+f (L.coeff 0) := by
  have C5 : L.coeff 5=1 := deg ▸ hm.coeff_natDegree
  conv_lhs => rw [L.as_sum_range_C_mul_X_pow' (show L.natDegree<6 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval₂_add,eval₂_zero,eval₂_mul,
    eval₂_C,eval₂_pow,eval₂_X,eval₂_one,C5,map_one]
  ring

theorem scaled_coordinates (b : ℚ) {c : ℚ} (cn : c≠0) {L : ℚ[X]}
    (hm : L.Monic) (deg : L.natDegree=5) :
    scaled b c L=⟨realPart b c L,imagPart b c L⟩ := by
  let T := tPlus b c
  let I := invT b c
  have E : T*I=1 := t_mul_invT b cn
  have cancel (n : ℕ) : T^(n+2)*I^2=T^n := by
    rw [pow_add,mul_assoc,←mul_pow,E,one_pow,mul_one]
  have E1 : T*I^2=I := by rw [pow_two,←mul_assoc,E,one_mul]
  have expand : scaled b c L=T^3+rationals b c (L.coeff 4)*T^2+
      rationals b c (L.coeff 3)*T+rationals b c (L.coeff 2)+
      rationals b c (L.coeff 1)*I+rationals b c (L.coeff 0)*I^2 := by
    unfold scaled
    rw [eval_monic_five _ hm deg]
    change (T^5+_*T^4+_*T^3+_*T^2+_*T+_)*I^2=_
    simp only [add_mul,mul_assoc,cancel 3,cancel 2,cancel 1,cancel 0,E1,pow_one,pow_zero,mul_one]
  rw [expand]
  apply QuadraticAlgebra.ext <;>
    simp [T,I,tPlus,tMinus,invT,base,rationals,realPart,imagPart,pow_succ,map_ofNat] <;> ring

theorem realPart_degree (b c : ℚ) (L : ℚ[X]) : (realPart b c L).natDegree≤3 := by
  unfold realPart u w
  compute_degree!

theorem imagPart_degree (b c : ℚ) (L : ℚ[X]) : (imagPart b c L).natDegree≤2 := by
  unfold imagPart u w
  compute_degree!

def normConstant (b c r₀ : ℚ) (r : K) : ℚ := numeratorConstant b r₀ r/c^2

theorem scaled_norm {b c r₀ : ℚ} {r : K} (cn : c≠0) (h₀ : r₀^2=b^2-c)
    (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c) :
    QuadraticAlgebra.norm (scaled b c (branchPolynomial b r₀ r))=
      C (normConstant b c r₀ r)*curve ℚ := by
  have H : QuadraticAlgebra.norm (tMinus b c)=C c := by
    change w b*w b+0*w b*(-1)-u b c*(-1)*(-1)=C c
    unfold u
    ring
  have E : QuadraticAlgebra.norm (invT b c)=C c⁻¹ := by
    rw [invT,map_mul,H]
    change QuadraticAlgebra.norm (base b c (C c⁻¹))*C c=C c⁻¹
    change QuadraticAlgebra.norm (algebraMap ℚ[X] (Conic b c) (C c⁻¹))*C c=C c⁻¹
    rw [QuadraticAlgebra.norm_algebraMap,←C_pow,←C_mul]
    congr 1
    field_simp [cn]
  rw [scaled,map_mul,map_pow,eval_norm h₀ hθ,E,←C_pow]
  unfold normConstant
  rw [show numeratorConstant b r₀ r/c^2=numeratorConstant b r₀ r*(c⁻¹)^2 by
    rw [div_eq_mul_inv,inv_pow],C_mul]
  ring

/-- Quadratic conic interpolation from the two rational branch orbits. -/
theorem conic_identity {b c r₀ : ℚ} {r : K} (cn : c≠0) (h₀ : r₀^2=b^2-c)
    (hθ : r^2=(theta+algebraMap ℚ K b)^2-algebraMap ℚ K c) :
    ∃ (R S : ℚ[X]) (k : ℚ), k≠0 ∧ R.natDegree≤3 ∧ S.natDegree≤2 ∧
      R^2-u b c*S^2=C k*curve ℚ := by
  let L := branchPolynomial b r₀ r
  let R := realPart b c L
  let S := imagPart b c L
  refine ⟨R,S,normConstant b c r₀ r,
    div_ne_zero (numeratorConstant_ne_zero cn h₀ hθ) (pow_ne_zero 2 cn),
    realPart_degree b c L,imagPart_degree b c L,?_⟩
  have H := scaled_norm cn h₀ hθ
  rw [scaled_coordinates b cn (branchPolynomial_monic _ _ _) (branchPolynomial_degree _ _ _)] at H
  simpa [R,S,L,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using H

#print axioms scaled_coordinates
#print axioms scaled_norm
#print axioms conic_identity
end
end MagicSquareCenter.MixedHalvingConic
