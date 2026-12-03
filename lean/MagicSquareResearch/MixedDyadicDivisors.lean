import MagicSquareResearch.MixedDyadicDivisorsLift
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div

/-! Local reduced Mumford representatives on the monic quintic. -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
noncomputable section

def quartic {A : Type*} [CommRing A] (x : A) := x^4-16*x^3+126*x^2+80*x+1
def curve {A : Type*} [CommRing A] (x : A) := x*quartic x
def quad {A : Type*} [CommRing A] (a b : A) : A[X] := X^2+(C a*X+C b)
def u : Q[X] := quad (-30) (-23)
def remPoly : Q[X] := 537248*X+401856

/-- Reduced Mumford conditions for the monic quintic. -/
def Mumford (U V : Q[X]) : Prop :=
  U.Monic ∧ U.degree ≤ 2 ∧ V.degree < U.degree ∧ U ∣ V^2-curve X

theorem quad_monic_degree (a b : Q) : (quad a b).Monic ∧ (quad a b).degree=2 := by
  constructor
  · exact monic_X_pow_add degree_linear_lt
  · simpa [quad,add_assoc] using (degree_quadratic (a:=(1:Q)) (b:=a) (c:=b) one_ne_zero)

theorem point_mumford {a y : Q} (on_curve : y^2=curve a) : Mumford (X-C a) (C y) := by
  refine ⟨monic_X_sub_C _,?_,?_,dvd_iff_isRoot.mpr ?_⟩
  · rw [degree_X_sub_C]; decide
  · rw [degree_X_sub_C]; exact degree_C_le.trans_lt (by decide)
  · change eval a _=0
    simpa [curve,quartic] using sub_eq_zero.mpr on_curve

theorem zero_divisor : Mumford (X-C (0:Q)) 0 := by
  simpa using (point_mumford (a:=0) (y:=0) (by norm_num [curve,quartic]))

theorem minus124_divisor : ∃ y : Q, y≠0 ∧ y^2=curve (-124) ∧ Mumford (X-C (-124)) (C y) := by
  obtain ⟨y,E,H⟩ := rational_abscissa
  have P : y^2=curve (-124) := by norm_num [curve,quartic]; exact E
  exact ⟨y,H,P,point_mumford P⟩

/-- The factor 1/s converts the square of R+k into R in the quadratic algebra. -/
theorem quadratic_divisor : ∃ k s : Q, k^2= -236297216 ∧ s^2=16921152+2*k ∧ s≠0 ∧
    Mumford u (C s⁻¹*(remPoly+C k)) := by
  obtain ⟨k,s,K,S,nz,_⟩ := norm_witness
  let f : O →+* Q := PadicInt.Coe.ringHom
  have K' : (f k)^2 = -236297216 := by simpa only [map_pow,map_neg,map_ofNat] using congrArg f K
  have S' : (f s)^2=16921152+2*f k := by simpa only [map_pow,map_ofNat,map_add,map_mul] using congrArg f S
  have nz' : f s≠0 := PadicInt.coe_ne_zero.mpr nz
  refine ⟨f k,f s,K',S',nz',(quad_monic_degree _ _).1,le_of_eq (quad_monic_degree _ _).2,?_,?_⟩
  · rw [show u.degree=2 from (quad_monic_degree _ _).2]
    rw [degree_C_mul (inv_ne_zero nz')]
    unfold remPoly
    compute_degree; decide
  · let q : Q[X] := X^3+14*X^2+569*X+17472
    have KS : (C (f k):Q[X])^2= -236297216 := by simpa only [map_pow,map_neg,map_ofNat] using congrArg (C : Q →+* Q[X]) K'
    have SS : (C (f s):Q[X])^2=16921152+2*C (f k) := by simpa only [map_pow,map_add,map_mul,map_ofNat] using congrArg (C : Q →+* Q[X]) S'
    have E : (remPoly+C (f k))^2-(C (f s))^2*curve X =
        u*(288635413504-(C (f s))^2*q) := by
      rw [SS]
      unfold remPoly u quad curve quartic q
      simp only [map_neg,map_ofNat]
      linear_combination KS
    have inv : C (f s)⁻¹ ^2 * (C (f s):Q[X])^2=1 := by
      rw [←mul_pow,←map_mul,inv_mul_cancel₀ nz',map_one,one_pow]
    refine ⟨C (f s)⁻¹^2*(288635413504-C (f s)^2*q),?_⟩
    linear_combination C (f s)⁻¹^2*E + curve X*inv

/-- Over any extension a root of U gives the actual point (x,V(x)). -/
theorem point_of_mumford {E : Type*} [Field E] [Algebra Q E] {U V : Q[X]}
    (M : Mumford U V) {x : E} (H : aeval x U=0) : (aeval x V)^2=curve x := by
  obtain ⟨q,hq⟩ := M.2.2.2
  have eq := congrArg (aeval x : Q[X] →ₐ[Q] E) hq
  simpa [curve,quartic,H,sub_eq_zero,map_ofNat] using eq

#print axioms quadratic_divisor
#print axioms minus124_divisor
#print axioms point_of_mumford
end
end MagicSquareCenter.MixedDyadicDivisors
