import MagicSquareResearch.Circle34225OtherTwists
import MagicSquareResearch.Circle3721Endpoint

/-! A simultaneous lift and one point condition on the elliptic product quotient. -/
namespace Circle34225Other
open MagicSquareCircleVariableSplit MagicSquareCoupled

private theorem base : (20064/34225:ℚ)*ht 8 11=4*off 8 11 := by norm_num [ht,off]

theorem common_parameter {z w : ℚ} (circle : z^2+w^2=1) (test : corners (20064*w/34225)) :
    ∃ m n : ℤ, IsCoprime m n ∧ ((20064/34225:ℚ)*w)*ht (m:ℚ) n=4*off (m:ℚ) n ∧
      (quartic (8:ℚ) 11 m n*partner (8:ℚ) 11 m n=(z*off 8 11*ht (m:ℚ) n)^2) ∧
      (z=0 ∨ ∃ d : ℤ, allowed d ∧ Joint d m n) := by
  obtain ⟨m,n,cp,par⟩ := (corners_iff_parameter _).mp test
  rw [show 20064*w/34225=(20064/34225)*w by ring] at par
  have H := cover_equation base par circle
  refine ⟨m,n,cp,par,H,?_⟩
  by_cases zero : quartic (8:ℤ) 11 m n*partner 8 11 m n=0
  · have eq : quartic (8:ℚ) 11 m n*partner (8:ℚ) 11 m n=0 := by unfold partner quartic at *; exact_mod_cast zero
    rw [eq,eq_comm,sq_eq_zero_iff] at H
    rcases mul_eq_zero.mp H with f|g
    · exact Or.inl ((mul_eq_zero.mp f).resolve_right (by norm_num [off]))
    · exfalso
      have g0 := sq_eq_zero_iff.mp g
      obtain ⟨i,j,e⟩ := cp
      have mz : m=0 := by exact_mod_cast (show (m:ℚ)=0 by nlinarith only [sq_nonneg (m:ℚ),sq_nonneg (n:ℚ),g0])
      have nz : n=0 := by exact_mod_cast (show (n:ℚ)=0 by nlinarith only [sq_nonneg (m:ℚ),sq_nonneg (n:ℚ),g0])
      simp [mz,nz] at e
  · have sq : IsSquare (quartic (8:ℤ) 11 m n*partner 8 11 m n) := by
      apply Rat.isSquare_intCast_iff.mp
      refine (isSquare_iff_exists_sq _).mpr ⟨z*off 8 11*ht (m:ℚ) n,?_⟩
      simpa only [partner,quartic,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using H
    obtain ⟨d,sf,dv,dy,_,a,b⟩ := filtered_classes (u:=8) (v:=11) (by decide) cp (mul_ne_zero_iff.mp zero).1 sq
    exact Or.inr ⟨d,signed_classes sf cp dv dy ⟨a,b⟩,a,b⟩

theorem circle_of_joint {m n d : ℤ} {w : ℚ} (den : ht (m:ℚ) n≠0)
    (test : ((20064/34225:ℚ)*w)*ht (m:ℚ) n=4*off (m:ℚ) n)
    (dn : d≠0) (j : Joint d m n) : ∃ z : ℚ, z^2+w^2=1 := by
  apply (circle_iff_quartic_square base test (mul_ne_zero (by norm_num [off]) den)).mpr
  obtain ⟨r,R⟩ := j.1.exists_sq
  obtain ⟨s,S⟩ := j.2.exists_sq
  have A : (d:ℚ)*quartic 8 11 (m:ℚ) n=(r:ℚ)^2 := by unfold quartic at *; exact_mod_cast R
  have B : (d:ℚ)*partner 8 11 (m:ℚ) n=(s:ℚ)^2 := by unfold partner quartic at *; exact_mod_cast S
  refine (isSquare_iff_exists_sq _).mpr ⟨(r:ℚ)*s/d,?_⟩
  rw [div_pow,mul_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast dn : (d:ℚ)≠0)),←A,←B]
  ring


end Circle34225Other
