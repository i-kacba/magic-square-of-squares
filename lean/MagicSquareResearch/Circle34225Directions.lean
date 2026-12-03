import MagicSquareResearch.Circle34225Endpoint

/-! The sign and the projective parameter of every squarefree simultaneous lift. -/
namespace Circle34225
open MagicSquareCircleVariableSplit

/-- Each row gives the signed twist and one primitive direction (a:b). -/
def directions : List (ℤ × ℤ × ℤ) := [
  (1,1,0),(1,0,1),(-1,1,1),(-1,-1,1),
  (257,4,13),(257,-4,13),(257,13,4),(257,-13,4),
  (-257,9,17),(-257,-9,17),(-257,17,9),(-257,-17,9)]

private theorem boundary_direction {m n : ℤ}
    (h : off m n=0 ∨ quartic (4:ℤ) 13 m n*partner 4 13 m n=0) :
    ∃ r∈directions, m*r.2.2=n*r.2.1 := by
  have E : n*m*(m-n)*(m+n)*(13*m-4*n)*(13*m+4*n)*(4*m-13*n)*(4*m+13*n)*
      (17*m-9*n)*(17*m+9*n)*(9*m-17*n)*(9*m+17*n)=0 := by
    rcases h with h|h
    · unfold off at h; linear_combination -(13*m-4*n)*(13*m+4*n)*(4*m-13*n)*(4*m+13*n)*
        (17*m-9*n)*(17*m+9*n)*(9*m-17*n)*(9*m+17*n)*h
    · unfold partner quartic at h; linear_combination n*m*(m-n)*(m+n)*h
  simp only [mul_eq_zero] at E
  simp [directions]
  omega

private def JR (d m n : ℚ) : Prop :=
  IsSquare (d*quartic 4 13 m n) ∧ IsSquare (d*partner 4 13 m n)

private theorem cast_joint {d m n : ℤ} : Joint d m n ↔ JR d m n := by
  simp only [Joint,JR,← Rat.isSquare_intCast_iff,partner,quartic,Int.cast_mul,Int.cast_sub,
    Int.cast_pow,Int.cast_ofNat,Int.cast_add]

private theorem scale_joint {d a b : ℚ} (h : JR d a b) (t : ℚ) : JR d (a*t) (b*t) := by
  obtain ⟨r,R⟩ := h.1.exists_sq
  obtain ⟨s,S⟩ := h.2.exists_sq
  exact ⟨(isSquare_iff_exists_sq _).mpr ⟨r*t^2,by unfold quartic at *; linear_combination t^4*R⟩,
    (isSquare_iff_exists_sq _).mpr ⟨s*t^2,by unfold partner quartic at *; linear_combination t^4*S⟩⟩

private theorem same_ray {d m n a b : ℤ} (mn : m≠0 ∨ n≠0) (ab : a≠0 ∨ b≠0)
    (ray : m*b=n*a) : Joint d m n ↔ Joint d a b := by
  have R : (m:ℚ)*b=(n:ℚ)*a := by exact_mod_cast ray
  obtain ⟨t,nt,A,B⟩ : ∃ t : ℚ, t≠0 ∧ (m:ℚ)=(a:ℚ)*t ∧ (n:ℚ)=(b:ℚ)*t := by
    by_cases h : a=0
    · have nb : (b:ℚ)≠0 := by exact_mod_cast ab.resolve_left (not_not.mpr h)
      have M : m=0 := (mul_eq_zero.mp (by simpa [h] using ray : m*b=0)).resolve_right
        (by exact_mod_cast nb)
      have nn : (n:ℚ)≠0 := by exact_mod_cast mn.resolve_left (not_not.mpr M)
      exact ⟨(n:ℚ)/b,div_ne_zero nn nb,by simp [h,M],by field_simp⟩
    · have na : (a:ℚ)≠0 := by exact_mod_cast h
      have nm : m≠0 := by
        intro z
        have N := (mul_eq_zero.mp (by simpa [z] using ray.symm : n*a=0)).resolve_right h
        exact mn.elim (fun v => v z) (fun v => v N)
      exact ⟨(m:ℚ)/a,div_ne_zero (by exact_mod_cast nm) na,by field_simp,by field_simp; linarith only [R]⟩
  rw [cast_joint,cast_joint,A,B]
  refine ⟨fun h => ?_,fun h => scale_joint h t⟩
  simpa only [mul_assoc,mul_inv_cancel₀ nt,mul_one] using scale_joint h t⁻¹

private theorem unique_core {d c f : ℤ} (sd : Squarefree d) (sc : Squarefree c) (fn : f≠0)
    (df : IsSquare (d*f)) (cf : IsSquare (c*f)) : d=c := by
  obtain ⟨r,R⟩ := df.exists_sq
  obtain ⟨s,S⟩ := cf.exists_sq
  have H : ((d:ℚ)*c)*(f:ℚ)^2=((r:ℚ)*s)^2 := by
    exact_mod_cast (show d*c*f^2=(r*s)^2 by rw [mul_pow,←R,←S]; ring)
  have sq : IsSquare (d*c) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨((r:ℚ)*s)/f,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast fn : (f:ℚ)≠0)),Int.cast_mul]
    exact H
  have divides {u v : ℤ} (sf : Squarefree u) (ww : IsSquare (u*v)) : u∣v := by
    obtain ⟨w,W⟩ := ww.exists_sq
    obtain ⟨b,B⟩ := sf.isRadical 2 w (W ▸ dvd_mul_right u v)
    refine ⟨b^2,mul_left_cancel₀ sf.ne_zero ?_⟩
    rw [W,B]; ring
  have absEq := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (divides sd sq))
    (Int.natAbs_dvd_natAbs.mpr (divides sc (mul_comm c d ▸ sq)))
  have eq := congrArg (fun n : ℕ => (n:ℤ)^2) absEq
  simp only [Int.natCast_natAbs,sq_abs] at eq
  rcases eq_or_eq_neg_of_sq_eq_sq d c eq with e|e
  · exact e
  · exfalso; have P := sq.nonneg; rw [e] at P; nlinarith only [P,sq_pos_of_ne_zero sc.ne_zero]

private theorem controls : ∀ r∈directions, (r.2.1≠0 ∨ r.2.2≠0) ∧ Squarefree r.1.natAbs ∧
    Joint r.1 r.2.1 r.2.2 ∧
    (quartic (4:ℤ) 13 r.2.1 r.2.2≠0 ∨ partner (4:ℤ) 13 r.2.1 r.2.2≠0) := by
  unfold Joint
  decide +kernel

theorem signed_directions {d m n : ℤ} (sf : Squarefree d) (cp : IsCoprime m n) :
    Joint d m n ↔ ∃ r∈directions, d=r.1 ∧ m*r.2.2=n*r.2.1 := by
  have mn : m≠0 ∨ n≠0 := by
    by_contra! h
    obtain ⟨i,j,e⟩ := cp
    simp [h.1,h.2] at e
  constructor
  · intro j
    obtain ⟨r,inr,ray⟩ := boundary_direction (joint_boundary cp sf.ne_zero j)
    obtain ⟨ab,sc,ok,nz⟩ := controls r inr
    have j' := (same_ray mn ab ray).mp j
    refine ⟨r,inr,?_,ray⟩
    rcases nz with h|h
    · exact unique_core sf (Int.squarefree_natAbs.mp sc) h j'.1 ok.1
    · exact unique_core sf (Int.squarefree_natAbs.mp sc) h j'.2 ok.2
  · rintro ⟨r,inr,rfl,ray⟩
    obtain ⟨ab,_,ok,_⟩ := controls r inr
    exact (same_ray mn ab ray).mpr ok

theorem occurring_twists {d : ℤ} (sf : Squarefree d) :
    (∃ m n : ℤ, IsCoprime m n ∧ Joint d m n) ↔ allowed d := by
  constructor
  · rintro ⟨m,n,cp,j⟩
    obtain ⟨r,hr,rfl,_⟩ := (signed_directions sf cp).mp j
    exact (by decide +kernel : ∀ t∈directions, allowed t.1) r hr
  · intro h
    simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨0,1,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),signed_controls.1⟩
    · exact ⟨1,1,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),signed_controls.2.1⟩
    · exact ⟨4,13,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),signed_controls.2.2.1⟩
    · exact ⟨17,9,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),signed_controls.2.2.2⟩

end Circle34225
