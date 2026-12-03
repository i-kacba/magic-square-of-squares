import MagicSquareResearch.TripleLightQuinticQuotient

/-! A rational Weierstrass model and the precise missing square conditions. -/
namespace MagicSquareCenter.TripleLightQuinticQuotient

def delta (t z : ℚ) : ℚ := 1+4*z*(t+1)
def moment (t z : ℚ) : ℚ := 2*t*(t+1)*z-1
def selectedNumerator (t z : ℚ) : ℚ := delta t z-8*z*(1-z)*(t+2)^2

def signedNorm (t z : ℚ) : ℚ := selectedNumerator t z/moment t z

def ellipticQuad (m z : ℚ) : ℚ :=
  (4*z)^2+(2*m^2+m-5)*(4*z)+m^4+3*m^3-5*m^2-3*m+4

def Weierstrass (X Y : ℚ) : Prop := Y^2+X*Y=X^3-X+9

def liftNumerator (X Y : ℚ) : ℚ := 2*Y-X^2+2*X+10

theorem plane_identity (t z : ℚ) :
    selectedNumerator t z ^ 2-delta t z*moment t z^2 =
      -4*z*(t-4*z+3)*quad t z := by
  unfold selectedNumerator delta moment quad leading trace constant
  ring

theorem weighted_identity {t z m : ℚ} (D : delta t z=m^2) (zn : z≠0) :
    8*z*(selectedNumerator t z-m*moment t z)=(4*z-1-m)*ellipticQuad m z := by
  have E : t=(m^2-1-4*z)/(4*z) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) zn)).mpr
    unfold delta at D
    linear_combination D
  rw [E]
  unfold selectedNumerator delta moment ellipticQuad
  field_simp [zn]
  ring

theorem ellipticQuad_iff {t z m : ℚ} (zn : z≠0) (C : t≠4*z-3) (D : delta t z=m^2) :
    selectedNumerator t z=m*moment t z ↔ ellipticQuad m z=0 := by
  have F : 4*z-1-m≠0 := by
    intro em
    have H : m=4*z-1 := by linarith
    have D' := D
    rw [H] at D'
    unfold delta at D'
    have V : (4*z)*(t-(4*z-3))=0 := by linear_combination D'
    exact C (sub_eq_zero.mp ((mul_eq_zero.mp V).resolve_left (mul_ne_zero (by norm_num) zn)))
  have K := weighted_identity D zn
  constructor
  · intro E
    rw [E,sub_self,mul_zero] at K
    exact (mul_eq_zero.mp K.symm).resolve_left F
  · intro E
    rw [E,mul_zero] at K
    exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left (mul_ne_zero (by norm_num) zn))

theorem weierstrass_coordinates (m z : ℚ) :
    Weierstrass (-2*m) (8*z+2*m^2+2*m-5) ↔ ellipticQuad m z=0 := by
  unfold Weierstrass ellipticQuad
  constructor <;> intro H
  · linear_combination H/4
  · linear_combination 4*H

/-- The selected norm gives a point on the lower genus quotient. Each
missing square is one sixteenth of an explicit Weierstrass function. -/
theorem to_weierstrass {t z : ℚ} (zn : z≠0) (C : t≠4*z-3) (MN : moment t z≠0)
    (Q : quad t z=0) :
    let m := signedNorm t z
    let X := -2*m
    let Y := 8*z+2*m^2+2*m-5
    delta t z=m^2 ∧ Weierstrass X Y ∧ liftNumerator X Y=16*z ∧ 16-liftNumerator X Y=16*(1-z) := by
  let m := signedNorm t z
  change delta t z=m^2 ∧ Weierstrass (-2*m) (8*z+2*m^2+2*m-5) ∧ _ ∧ _
  have M : selectedNumerator t z=m*moment t z := by
    exact ((div_eq_iff MN).mp (show selectedNumerator t z/moment t z=m from rfl))
  have D : delta t z=m^2 := by
    have H := plane_identity t z
    rw [Q,mul_zero,M,mul_pow,sub_eq_zero] at H
    exact (mul_right_cancel₀ (pow_ne_zero _ MN) H).symm
  have W := (weierstrass_coordinates m z).mpr ((ellipticQuad_iff zn C D).mp M)
  exact ⟨D,W,by unfold liftNumerator; ring,by unfold liftNumerator; ring⟩

/-- Reverse the change of variables away from the zero of z and the
cubic component, keeping the signed root m. -/
theorem from_weierstrass {X Y : ℚ} (W : Weierstrass X Y) :
    let m := -X/2
    let z := liftNumerator X Y/16
    let t := (m^2-1)/(4*z)-1
    z≠0 → t≠4*z-3 → moment t z≠0 →
      quad t z=0 ∧ signedNorm t z=m := by
  let m := -X/2
  let z := liftNumerator X Y/16
  let t := (m^2-1)/(4*z)-1
  change z≠0 → t≠4*z-3 → moment t z≠0 → quad t z=0 ∧ signedNorm t z=m
  intro zn C MN
  have D : delta t z=m^2 := by
    unfold delta t
    field_simp [zn]
    ring
  have E : Y=8*z+2*m^2+2*m-5 := by unfold z m liftNumerator; ring
  have F : X= -2*m := by unfold m; ring
  have WE : Weierstrass (-2*m) (8*z+2*m^2+2*m-5) := by rwa [←E,←F]
  have H := (ellipticQuad_iff zn C D).mpr ((weierstrass_coordinates m z).mp WE)
  constructor
  · have V := plane_identity t z
    rw [H,D,mul_pow,sub_self] at V
    have fac : -4*z*(t-4*z+3)≠0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) zn) (by intro h; apply C; linarith)
    exact (mul_eq_zero.mp V.symm).resolve_left fac
  · exact (div_eq_iff MN).mpr H

/-- These two Weierstrass points pass the two square tests with z at an
endpoint. They serve as controls for retaining strict physical bounds. -/
theorem endpoint_controls :
    Weierstrass 2 3 ∧ liftNumerator 2 3=16 ∧
    Weierstrass 2 (-5) ∧ liftNumerator 2 (-5)=0 := by
  norm_num [Weierstrass,liftNumerator]

#print axioms weierstrass_coordinates
#print axioms to_weierstrass
#print axioms from_weierstrass
#print axioms endpoint_controls
end MagicSquareCenter.TripleLightQuinticQuotient

