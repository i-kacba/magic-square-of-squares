import MagicSquareResearch.Circle289IndividualClasses

/-! The two quartic covers for a variable rational leg with two square corners. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

def ht {R : Type*} [CommRing R] (u v : R) := (v^2+u^2)^2
def off {R : Type*} [CommRing R] (u v : R) := u*v*(v^2-u^2)

def quartic {R : Type*} [CommRing R] (u v m n : R) :=
  (v^2*m^2-u^2*n^2)*(u^2*m^2-v^2*n^2)
def partner {R : Type*} [CommRing R] (u v m n : R) := quartic (v-u) (v+u) m n

theorem split_identity {R : Type*} [CommRing R] (u v m n : R) :
    quartic u v m n * partner u v m n =
      (off u v * ht m n)^2 - (ht u v * off m n)^2 := by
  unfold partner quartic off ht
  ring

/-- Homogeneous rotation, valid at the pole and infinity as well. -/
theorem rotation {R : Type*} [CommRing R] (u v m n : R) :
    quartic u v (m+n) (n-m) = -partner u v m n ∧
    partner u v (m+n) (n-m) = -16*quartic u v m n := by
  unfold partner quartic
  constructor <;> ring

private theorem affine_parameter {k : ℚ} (h : corners k) :
    ∃ t : ℚ, k*ht t 1=4*off t 1 := by
  obtain ⟨a,ea⟩ := h.2.exists_sq
  obtain ⟨b,eb⟩ := h.1.exists_sq
  let A := |a|
  let B := |b|
  have A2 : A^2=1+k := by simpa [A] using ea.symm
  have B2 : B^2=1-k := by simpa [B] using eb.symm
  have AB : A^2+B^2=2 := by linarith only [A2,B2]
  have den : 0<2+A+B := by dsimp [A,B]; positivity
  let t := (A-B)/(2+A+B)
  have recA : A*(1+t^2)=1+2*t-t^2 := by
    dsimp [t]; field_simp [den.ne']; linear_combination (2*A+2)*AB
  refine ⟨t,?_⟩
  unfold ht off
  linear_combination ((A*(1+t^2))+(1+2*t-t^2))*recA - (1+t^2)^2*A2

private theorem rational_corners {k m n : ℚ} (nz : n^2+m^2≠0) (e : k*ht m n=4*off m n) :
    corners k := by
  unfold corners
  unfold ht off at e
  constructor
  · refine (isSquare_iff_exists_sq _).mpr ⟨(n^2-2*m*n-m^2)/(n^2+m^2),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ nz)]
    linear_combination -e
  · refine (isSquare_iff_exists_sq _).mpr ⟨(n^2+2*m*n-m^2)/(n^2+m^2),?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ nz)]
    linear_combination e

/-- A projective primitive parameter for every square-corner leg, and its converse. -/
theorem corners_iff_parameter (k : ℚ) : corners k ↔
    ∃ m n : ℤ, IsCoprime m n ∧ k*ht (m:ℚ) n=4*off (m:ℚ) n := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := affine_parameter h
    refine ⟨t.num,t.den,Int.isCoprime_iff_nat_coprime.mpr (by simpa using t.reduced),?_⟩
    have dn : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
    unfold ht off at e ⊢
    rw [←t.num_div_den] at e
    push_cast
    field_simp [dn] at e
    linear_combination e
  · rintro ⟨m,n,cop,e⟩
    apply rational_corners _ e
    intro H
    obtain ⟨x,y,h⟩ := cop
    have mn : (m:ℚ)=0 := by nlinarith only [H,sq_nonneg (n:ℚ),sq_nonneg (m:ℚ)]
    have nn : (n:ℚ)=0 := by nlinarith only [H,sq_nonneg (n:ℚ),sq_nonneg (m:ℚ)]
    have mz : m=0 := by exact_mod_cast mn
    have nz : n=0 := by exact_mod_cast nn
    simp [mz,nz] at h

theorem cover_equation {k w z u v m n : ℚ} (base : k*ht u v=4*off u v)
    (test : (k*w)*ht m n=4*off m n) (circle : z^2+w^2=1) :
    quartic u v m n * partner u v m n = (z*off u v*ht m n)^2 := by
  have H : off u v*w*ht m n=ht u v*off m n := by
    linear_combination (ht u v*test-w*ht m n*base)/4
  rw [split_identity]
  linear_combination (off u v*w*ht m n + ht u v*off m n)*H - (off u v*ht m n)^2*circle

theorem circle_iff_quartic_square {k w u v m n : ℚ} (base : k*ht u v=4*off u v)
    (test : (k*w)*ht m n=4*off m n) (nz : off u v * ht m n ≠ 0) :
    (∃ z : ℚ, z^2+w^2=1) ↔ IsSquare (quartic u v m n*partner u v m n) := by
  constructor
  · rintro ⟨z,c⟩
    exact (isSquare_iff_exists_sq _).mpr ⟨_,cover_equation base test c⟩
  · rintro ⟨r,hr⟩
    have H : off u v*w*ht m n=ht u v*off m n := by
      linear_combination (ht u v*test-w*ht m n*base)/4
    refine ⟨r/(off u v*ht m n),?_⟩
    rw [split_identity] at hr
    rw [div_pow, ← eq_sub_iff_add_eq, div_eq_iff (pow_ne_zero _ nz)]
    linear_combination (off u v*w*ht m n+ht u v*off m n)*H - hr

/-- One general split elliptic model for any single quartic twist. -/
theorem twist_map {u v d m n s : ℚ} (eq : s^2=d*quartic u v m n) (den : u*m-v*n≠0) :
    let g := 2*u*v
    let h := u^2+v^2
    let x := d*g*h*(v*m-u*n)/(u*m-v*n)
    let y := d*g*h*(v^2-u^2)*s/(u*m-v*n)^2
    y^2=x*(x-d*g^2)*(x-d*h^2) := by
  dsimp only
  simp only [div_pow,mul_pow,eq]
  unfold quartic
  field_simp [den]
  ring

#print axioms corners_iff_parameter
#print axioms circle_iff_quartic_square
#print axioms rotation
#print axioms twist_map
end MagicSquareCircleVariableSplit
