import MagicSquareResearch.EFECoordinate
import MagicSquareResearch.EFESaturatedAxes

namespace ThreePrimeResidual.EFECoordinateGenus

open FullPrime EFEFullPrime EFECoordinate

def residualA {R : Type*} [CommRing R] (x y : R) : R :=
  x^7*y^3 + x^7*y - 2*x^6*y^2 + 2*x^5*y - x^4*y^2 - 2*x^4 +
    2*x^3*y^3 + x^3*y - 2*x^2*y^2 + 2*x*y - y^2 - 1

/-- Both aligned errors use denominator x²y on the split torus. -/
theorem aligned_A_factor {R : Type*} [CommRing R] (x y : R) :
    (x^4*y^2+x^4-x*y)*(1-y^2-x^4*y^2) -
      (1+y^2-x^3*y)*(x^4*y^2-x^4-1) = -(x*y+1)*residualA x y := by
  unfold residualA
  ring

def projectedA {R : Type*} [CommRing R] (w u : R) : R :=
  w^4*u + w^3*(u^3-2*u^2+2*u-2) + w^2*(-u^2+u) +
    w*(2*u^3-2*u^2+2*u-1) - u^2

theorem projection_identity {R : Type*} [CommRing R] (x y : R) :
    projectedA (x^2) (x*y) = x^2 * residualA x y := by
  unfold projectedA residualA
  ring

def projectedACubicCoeffs {R : Type*} [CommRing R] (w : R) : R × R × R × R :=
  (w^3+2*w, -2*w^3-w^2-2*w-1, w^4+2*w^3+w^2+2*w, -2*w^3-w)

theorem projection_cubic {R : Type*} [CommRing R] (w u : R) :
    let (a,b,c,d) := projectedACubicCoeffs w
    projectedA w u = a*u^3+b*u^2+c*u+d := by
  dsimp [projectedACubicCoeffs,projectedA]
  ring

def cubicDiscriminant {R : Type*} [CommRing R] (a b c d : R) : R :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def discTail {R : Type*} [CommRing R] (w : R) : R :=
  4 + 20 * w - 24 * w^2 + 95 * w^3 - 124 * w^4 + 218 * w^5 - 224 * w^6 + 313 * w^7 - 224 * w^8 + 218 * w^9 - 124 * w^10 + 95 * w^11 - 24 * w^12 + 20 * w^13 + 4 * w^14

def discTailDerivative {R : Type*} [CommRing R] (w : R) : R :=
  20 - 48 * w + 285 * w^2 - 496 * w^3 + 1090 * w^4 - 1344 * w^5 + 2191 * w^6 - 1792 * w^7 + 1962 * w^8 - 1240 * w^9 + 1045 * w^10 - 288 * w^11 + 260 * w^12 + 56 * w^13

theorem cubic_discriminant {R : Type*} [CommRing R] (w : R) :
    let (a,b,c,d) := projectedACubicCoeffs w
    cubicDiscriminant a b c d = -w * discTail w := by
  dsimp [projectedACubicCoeffs,cubicDiscriminant,discTail]
  ring

private def bezoutU {R : Type*} [CommRing R] (w : R) : R := 3 - 5 * w - 4 * w^2 - 5 * w^3 + 2 * w^4 - w^5 + 5 * w^6 - 2 * w^7 + 5 * w^8 + 5 * w^9 + 2 * w^10 - 4 * w^11 - w^12
private def bezoutV {R : Type*} [CommRing R] (w : R) : R := -2 * w - 2 * w^2 - 2 * w^3 - 3 * w^4 + 4 * w^5 + 3 * w^6 + 4 * w^7 + 3 * w^8 + 3 * w^9 - w^10 - 3 * w^12 + 4 * w^13
private def bezoutError {R : Type*} [CommRing R] (w : R) : R :=
  1 - 12 * w^2 - 19 * w^3 - 35 * w^4 - 44 * w^5 - 116 * w^6 + 73 * w^7 - 505 * w^8 + 553 * w^9 - 1041 * w^10 + 1279 * w^11 - 1199 * w^12 + 1519 * w^13 - 1122 * w^14 + 1533 * w^15 - 1170 * w^16 + 1689 * w^17 - 1452 * w^18 + 1807 * w^19 - 1320 * w^20 + 1204 * w^21 - 761 * w^22 + 459 * w^23 - 180 * w^24 + 76 * w^25 + 20 * w^26

theorem bezout_identity {R : Type*} [CommRing R] (w : R) :
    bezoutU w * discTail w + bezoutV w * discTailDerivative w = 1 + 11 * bezoutError w := by
  unfold bezoutU bezoutV discTail discTailDerivative bezoutError
  ring

theorem squarefree_certificate_mod_eleven :
    IsCoprime (discTail (Polynomial.X : Polynomial (ZMod 11)))
      (discTailDerivative (Polynomial.X : Polynomial (ZMod 11))) := by
  let w : Polynomial (ZMod 11) := Polynomial.X
  change IsCoprime (discTail w) (discTailDerivative w)
  refine ⟨bezoutU w, bezoutV w, ?_⟩
  rw [bezout_identity]
  have h : (11 : Polynomial (ZMod 11)) = 0 := by
    calc (11 : Polynomial (ZMod 11)) = Polynomial.C (11 : ZMod 11) :=
          (Polynomial.C_eq_natCast 11).symm
      _ = 0 := by rw [show (11 : ZMod 11) = 0 by decide,Polynomial.C_0]
  rw [h,zero_mul,add_zero]

def homogeneousA {R : Type*} [CommRing R] (A U C V : R) : R :=
  A^7*C^3 + A^7*C*V^2 - 2*A^6*U*C^2*V + 2*A^5*U^2*C*V^2 -
    A^4*U^3*C^2*V - 2*A^4*U^3*V^3 + 2*A^3*U^4*C^3 + A^3*U^4*C*V^2 -
    2*A^2*U^5*C^2*V + 2*A*U^6*C*V^2 - U^7*C^2*V - U^7*V^3

private def rawS {R : Type*} [CommRing R] (A U C V : R) : R :=
  U^4*V^2 + U^4*C^2 - A^3*U*C*V

private def rawT {R : Type*} [CommRing R] (A U C V : R) : R :=
  U^4*V^2 - U^4*C^2 - A^4*C^2

theorem homogeneous_factor {R : Type*} [CommRing R] (A U C V : R) :
    rawS U A V C * rawT A U C V - rawS A U C V * rawT U A V C =
      -(A*C+U*V) * homogeneousA A U C V := by
  unfold rawS rawT homogeneousA
  ring

private theorem full_frame_S (a c : G) :
    errorPlus (strippedColumn .A a c) false false =
      rawS (a^2) ((star a)^2) (c^2) ((star c)^2) := by
  rw [columns_model]
  norm_num [rawS, model, errorPlus, signed, star_pow, star_mul, Matrix.cons_val_two]
  ring

private theorem full_frame_T (a c : G) :
    errorMinus (strippedColumn .A a c) false false =
      rawT (a^2) ((star a)^2) (c^2) ((star c)^2) := by
  rw [columns_model]
  norm_num [rawT, model, errorMinus, signed, star_pow, star_mul, Matrix.cons_val_three]
  ring

theorem full_frame_factor (a c : G) :
    let z := strippedColumn .A a c
    let S := errorPlus z false false
    let T := errorMinus z false false
    star S*T-S*star T = -(a^2*c^2+(star a)^2*(star c)^2) *
      homogeneousA (a^2) ((star a)^2) (c^2) ((star c)^2) := by
  dsimp only
  rw [full_frame_S,full_frame_T]
  have hS : star (rawS (a^2) ((star a)^2) (c^2) ((star c)^2)) =
      rawS ((star a)^2) (a^2) ((star c)^2) (c^2) := by
    simp [rawS,star_pow,star_mul]; ring
  have hT : star (rawT (a^2) ((star a)^2) (c^2) ((star c)^2)) =
      rawT ((star a)^2) (a^2) ((star c)^2) (c^2) := by
    simp [rawT,star_pow,star_mul]; ring
  rw [hS,hT,homogeneous_factor]

private theorem trace_zero {S T : G} (h : proj S T = 0) : star S*T-S*star T = 0 := by
  have hi : (star S*T).im = 0 := h
  have self (w : G) (hw : w.im = 0) : w = star w := by ext <;> simp [hw]
  have he := self _ hi
  rw [star_mul,star_star,mul_comm (star T)] at he
  exact sub_eq_zero.mpr he

theorem saturated_frame_A {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (po : p % 2 = 1) {a c : G} (ha : normZ a = p) (hc : normZ c = r)
    (h : determinant .A a c false false false = 0) :
    homogeneousA (a^2) ((star a)^2) (c^2) ((star c)^2) = 0 := by
  have haxis : a^2*c^2+(star a)^2*(star c)^2 ≠ 0 := by
    intro he
    apply EFESaturatedAxes.no_conjugate_alignment hp hr hpr po ha hc
    exact Or.inr (eq_neg_of_add_eq_zero_left (by simpa [mul_pow,star_mul,star_pow,mul_comm] using he))
  have hz := trace_zero (show proj (errorPlus (strippedColumn .A a c) false false)
    (errorMinus (strippedColumn .A a c) false false) = 0 from h)
  rw [full_frame_factor] at hz
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr haxis)

theorem homogeneous_dehomogenization {K : Type*} [Field K] (A U C V : K)
    (hU : U ≠ 0) (hV : V ≠ 0) :
    homogeneousA A U C V = U^7*V^3*residualA (A/U) (C/V) := by
  unfold homogeneousA residualA
  field_simp [hU,hV]

theorem formal_tail_derivative {R : Type*} [CommRing R] :
    Polynomial.derivative (discTail (Polynomial.X : Polynomial R)) =
      discTailDerivative (Polynomial.X : Polynomial R) := by
  simp only [discTail,discTailDerivative,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_ofNat,Polynomial.derivative_X,
    Polynomial.derivative_X_pow,Polynomial.C_eq_natCast,zero_mul,zero_add,mul_one]
  norm_num
  ring

theorem frame_A_projected_point {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (po : p % 2 = 1) {a c : G} (ha : normZ a = p) (hc : normZ c = r)
    (h : determinant .A a c false false false = 0) :
    let x := ((a : ℂ)^2) / ((star a : G) : ℂ)^2
    let y := ((c : ℂ)^2) / ((star c : G) : ℂ)^2
    projectedA (x^2) (x*y) = 0 := by
  dsimp only
  have ha0 : a ≠ 0 := by
    intro he
    rw [he] at ha
    exact hp.ne_zero (by simpa [normZ,eq_comm] using ha)
  have hc0 : c ≠ 0 := by
    intro he
    rw [he] at hc
    exact hr.ne_zero (by simpa [normZ,eq_comm] using hc)
  have hU : (((star a : G) : ℂ)^2) ≠ 0 := by
    exact pow_ne_zero 2 (fun hh => ha0 (star_eq_zero.mp (GaussianInt.toComplex_eq_zero.mp hh)))
  have hV : (((star c : G) : ℂ)^2) ≠ 0 := by
    exact pow_ne_zero 2 (fun hh => hc0 (star_eq_zero.mp (GaussianInt.toComplex_eq_zero.mp hh)))
  have he := congrArg GaussianInt.toComplex (saturated_frame_A hp hr hpr po ha hc h)
  have he' : homogeneousA ((a:ℂ)^2) (((star a:G):ℂ)^2)
      ((c:ℂ)^2) (((star c:G):ℂ)^2) = 0 := by
    simpa only [homogeneousA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_zero] using he
  rw [homogeneous_dehomogenization _ _ _ _ hU hV] at he'
  have hz := (mul_eq_zero.mp he').resolve_left (mul_ne_zero (pow_ne_zero 7 hU) (pow_ne_zero 3 hV))
  rw [projection_identity, hz, mul_zero]


/-- Skew numerator with both A errors aligned to denominator x²y. -/
def alignedA {R : Type*} [CommRing R] (x y s t v : R) : R :=
  ((x^4*y^2)+s*x^4-t*(x*y))*(1-s*y^2-v*(x^4*y^2)) -
    (1+s*y^2-t*(x^3*y))*((x^4*y^2)-s*x^4-v)

/-- Skew numerator with both C errors aligned to denominator x²y. -/
def alignedC {R : Type*} [CommRing R] (x y s t v : R) : R :=
  ((x^4*y^2)+s-t*(x^3*y))*(1-s*(x^4*y^2)-v*x^4) -
    (1+s*(x^4*y^2)-t*(x*y))*((x^4*y^2)-s-v*y^2)

theorem flip_t {R : Type*} [CommRing R] (x y s t v : R) :
    alignedA (-x) y s t v = alignedA x y s (-t) v ∧
      alignedC (-x) y s t v = alignedC x y s (-t) v := by
  constructor
  · unfold alignedA
    ring
  · unfold alignedC
    ring

private theorem powersOfI {R : Type*} [CommRing R] (J : R) (h : J^2 = -1) :
    J^3 = -J ∧ J^4 = 1 := by
  constructor
  · rw [show (3:ℕ) = 2+1 by decide, pow_add, h]
    ring
  · rw [show (4:ℕ) = 2+2 by decide, pow_add, h]
    ring

theorem rotate_A {R : Type*} [CommRing R] (J x y s t v : R) (h : J^2 = -1) :
    alignedA (J*x) (J*y) s t v = -alignedA x y (-s) t (-v) := by
  obtain ⟨h3,h4⟩ := powersOfI J h
  have hc : J*J = -1 := by rw [← pow_two,h]
  have hxy : (J*x)*(J*y) = -(x*y) := by
    calc (J*x)*(J*y) = (J*J)*(x*y) := by ring
      _ = _ := by rw [hc]; ring
  have hxy' : (J*x)^3*(J*y) = x^3*y := by
    rw [mul_pow,h3]
    calc (-J*x^3)*(J*y) = -(J*J)*(x^3*y) := by ring
      _ = _ := by rw [hc]; ring
  unfold alignedA
  rw [hxy,hxy']
  simp only [mul_pow,h4,h,one_mul]
  ring

theorem rotate_C {R : Type*} [CommRing R] (J x y s t v : R) (h : J^2 = -1) :
    alignedC (J*x) (-(J*y)) s t v = -alignedC x y (-s) t v := by
  obtain ⟨h3,h4⟩ := powersOfI J h
  have hc : J*J = -1 := by rw [← pow_two,h]
  have hxy : (J*x)*(-(J*y)) = x*y := by
    calc (J*x)*(-(J*y)) = -(J*J)*(x*y) := by ring
      _ = _ := by rw [hc]; ring
  have hxy' : (J*x)^3*(-(J*y)) = -(x^3*y) := by
    rw [mul_pow,h3]
    calc (-J*x^3)*(-(J*y)) = (J*J)*(x^3*y) := by ring
      _ = _ := by rw [hc]; ring
  unfold alignedC
  rw [hxy,hxy',show (-(J*y))^2 = (J*y)^2 by ring]
  simp only [mul_pow,h4,h,one_mul]
  ring


#print axioms aligned_A_factor
#print axioms flip_t
#print axioms rotate_A
#print axioms rotate_C
#print axioms projection_identity
#print axioms cubic_discriminant
#print axioms squarefree_certificate_mod_eleven
#print axioms homogeneous_dehomogenization
#print axioms saturated_frame_A
#print axioms formal_tail_derivative
#print axioms frame_A_projected_point

end ThreePrimeResidual.EFECoordinateGenus
