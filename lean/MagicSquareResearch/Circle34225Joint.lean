import MagicSquareResearch.Circle34225Twists
import MagicSquareResearch.Circle3721Endpoint

/-! A simultaneous lift and one point condition on the elliptic product quotient. -/
namespace Circle34225
open MagicSquareCircleVariableSplit MagicSquareCoupled

private theorem base : (31824/34225:ℚ)*ht 4 13=4*off 4 13 := by norm_num [ht,off]

theorem common_parameter {z w : ℚ} (circle : z^2+w^2=1) (test : corners (31824*w/34225)) :
    ∃ m n : ℤ, IsCoprime m n ∧ ((31824/34225:ℚ)*w)*ht (m:ℚ) n=4*off (m:ℚ) n ∧
      (quartic (4:ℚ) 13 m n*partner (4:ℚ) 13 m n=(z*off 4 13*ht (m:ℚ) n)^2) ∧
      (z=0 ∨ ∃ d : ℤ, allowed d ∧ Joint d m n) := by
  obtain ⟨m,n,cp,par⟩ := (corners_iff_parameter _).mp test
  rw [show 31824*w/34225=(31824/34225)*w by ring] at par
  have H := cover_equation base par circle
  refine ⟨m,n,cp,par,H,?_⟩
  by_cases zero : quartic (4:ℤ) 13 m n*partner 4 13 m n=0
  · have eq : quartic (4:ℚ) 13 m n*partner (4:ℚ) 13 m n=0 := by unfold partner quartic at *; exact_mod_cast zero
    rw [eq,eq_comm,sq_eq_zero_iff] at H
    rcases mul_eq_zero.mp H with f|g
    · exact Or.inl ((mul_eq_zero.mp f).resolve_right (by norm_num [off]))
    · exfalso
      have g0 := sq_eq_zero_iff.mp g
      obtain ⟨i,j,e⟩ := cp
      have mz : m=0 := by exact_mod_cast (show (m:ℚ)=0 by nlinarith only [sq_nonneg (m:ℚ),sq_nonneg (n:ℚ),g0])
      have nz : n=0 := by exact_mod_cast (show (n:ℚ)=0 by nlinarith only [sq_nonneg (m:ℚ),sq_nonneg (n:ℚ),g0])
      simp [mz,nz] at e
  · have sq : IsSquare (quartic (4:ℤ) 13 m n*partner 4 13 m n) := by
      apply Rat.isSquare_intCast_iff.mp
      refine (isSquare_iff_exists_sq _).mpr ⟨z*off 4 13*ht (m:ℚ) n,?_⟩
      simpa only [partner,quartic,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using H
    obtain ⟨d,sf,dv,dy,_,a,b⟩ := filtered_classes (u:=4) (v:=13) (by decide) cp (mul_ne_zero_iff.mp zero).1 sq
    exact Or.inr ⟨d,signed_classes sf cp dv dy ⟨a,b⟩,a,b⟩

theorem circle_of_joint {m n d : ℤ} {w : ℚ} (den : ht (m:ℚ) n≠0)
    (test : ((31824/34225:ℚ)*w)*ht (m:ℚ) n=4*off (m:ℚ) n)
    (dn : d≠0) (j : Joint d m n) : ∃ z : ℚ, z^2+w^2=1 := by
  apply (circle_iff_quartic_square base test (mul_ne_zero (by norm_num [off]) den)).mpr
  obtain ⟨r,R⟩ := j.1.exists_sq
  obtain ⟨s,S⟩ := j.2.exists_sq
  have A : (d:ℚ)*quartic 4 13 (m:ℚ) n=(r:ℚ)^2 := by unfold quartic at *; exact_mod_cast R
  have B : (d:ℚ)*partner 4 13 (m:ℚ) n=(s:ℚ)^2 := by unfold partner quartic at *; exact_mod_cast S
  refine (isSquare_iff_exists_sq _).mpr ⟨(r:ℚ)*s/d,?_⟩
  rw [div_pow,mul_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast dn : (d:ℚ)≠0)),←A,←B]
  ring

/-- Only square abscissae in the open interval matter for this fiber. -/
def ProductGap : Prop := ∀ x y : ℚ, y^2=x*(x-31824^2)*(x-34225^2) →
  0<x → x<31824^2 → ¬ IsSquare x

theorem individual (cert : ProductGap) {z w : ℚ} (circle : z^2+w^2=1) :
    corners (31824*w/34225) ↔ z=0 ∨ w=0 := by
  constructor
  · rintro ⟨a,b⟩
    by_contra! h
    obtain ⟨p,hp⟩ := a.exists_sq
    obtain ⟨q,hq⟩ := b.exists_sq
    let x := (31824*w)^2
    let y := 31824^2*34225*w*z*p*q
    have d1 : x-31824^2= -31824^2*z^2 := by dsimp [x]; linear_combination 31824^2*circle
    have d2 : x-34225^2= -34225^2*(p*q)^2 := by
      dsimp [x]; rw [mul_pow p q,←hp,←hq]; ring
    have H : y^2=x*(x-31824^2)*(x-34225^2) := by rw [d1,d2]; dsimp [x,y]; ring
    exact cert x y H (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) h.2))
      (by have := sq_pos_of_ne_zero h.1; linarith only [d1,this])
      ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)
  · rintro (rfl|rfl)
    · rcases sq_eq_one_iff.mp (by simpa using circle : w^2=1) with h|h <;> rw [h] <;> norm_num [corners]
    · norm_num [corners]

def AxisRule : Prop := ∀ {z w : ℚ}, z^2+w^2=1 → corners (31824*w/34225) → z=0 ∨ w=0

theorem product_axis (cert : ProductGap) : AxisRule := fun c h => (individual cert c).mp h

theorem full_lifts (cert : AxisRule) {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (12593*z/34225) ∧ corners (31824*w/34225)) ↔ z=0 ∧ (w=1 ∨ w= -1) := by
  constructor
  · rintro ⟨hz,hw⟩
    rcases cert circle hw with e|e
    · exact ⟨e,sq_eq_one_iff.mp (by simpa [e] using circle : w^2=1)⟩
    · rcases sq_eq_one_iff.mp (by simpa [e] using circle : z^2=1) with h|h <;> norm_num [h,corners] at hz
  · rintro ⟨rfl,h|h⟩ <;> subst w <;> norm_num [corners]

/-- Globally represented boundary parameters for every locally surviving sign. -/
theorem signed_controls : Joint 1 0 1 ∧ Joint (-1) 1 1 ∧ Joint 257 4 13 ∧ Joint (-257) 17 9 := by
  unfold Joint; decide +kernel

theorem base3721_control {z w : ℚ} (h : z^2+w^2=1) :
    (corners (3479*z/3721) ∧ corners (1320*w/3721)) ↔ z=0 ∧ (w=1 ∨ w= -1) :=
  Circle3721.full_lifts h

end Circle34225
