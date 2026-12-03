import MagicSquareResearch.Circle34225OtherDescentClasses

/-! No rational upper-component points off the roots of the two elliptic quotients. -/
namespace Circle34225Other.Descent

private theorem inversion {d : Bool} {x : ℚ} (h : Upper d x) :
    dup d ((A d:ℚ)*B d/x) = dup d x := by
  obtain ⟨xp,ap,bp⟩ := h
  have na : (A d:ℚ)≠0 := by cases d <;> decide +kernel
  have nb : (B d:ℚ)≠0 := by cases d <;> decide +kernel
  have h1 : (A d:ℚ)*B d/x-A d= -(A d:ℚ)*(x-B d)/x := by field_simp; ring
  have h2 : (A d:ℚ)*B d/x-B d= -(B d:ℚ)*(x-A d)/x := by field_simp; ring
  unfold dup; rw [h1,h2]
  field_simp [xp.ne',ap.ne',bp.ne',na,nb]; ring

private theorem translate {d : Bool} {x : ℚ} (h : Upper d x)
    (c : Classes d x (classes3 d).1 (classes3 d).2.1 (classes3 d).2.2) :
    ∃ z, Split d z ∧ dup d z=dup d x := by
  let k : ℚ := (classes3 d).1
  let j : ℚ := (classes3 d).2.1
  let l : ℚ := (classes3 d).2.2
  obtain ⟨p,q,r,P,Q,R⟩ := c
  change x=k*p^2 at P
  change x-A d=j*q^2 at Q
  change x-B d=l*r^2 at R
  have kn : k≠0 := by cases d <;> decide +kernel
  have pn : p≠0 := by intro z; exact h.1.ne' (by simp [P,z])
  have na : (A d:ℚ)<0 := by cases d <;> decide +kernel
  have nb : (B d:ℚ)<0 := by cases d <;> decide +kernel
  have H : IsSquare ((A d:ℚ)*B d/k) ∧ IsSquare (-(A d:ℚ)*l/k) ∧ IsSquare (-(B d:ℚ)*j/k) := by
    cases d <;> decide +kernel
  let z := (A d:ℚ)*B d/x
  have zp : 0<z := div_pos (mul_pos_of_neg_of_neg na nb) h.1
  have za : z-A d= -(A d:ℚ)*(x-B d)/x := by dsimp [z]; field_simp [h.1.ne']; ring
  have zb : z-B d= -(B d:ℚ)*(x-A d)/x := by dsimp [z]; field_simp [h.1.ne']; ring
  refine ⟨z,⟨⟨zp,by linarith,by linarith⟩,?_,?_,?_⟩,inversion h⟩
  · rw [show z=((A d:ℚ)*B d/k)/p^2 by dsimp [z]; rw [P]; ring]
    exact H.1.div (IsSquare.sq p)
  · rw [za,R,P,show -(A d:ℚ)*(l*r^2)/(k*p^2)=(-(A d:ℚ)*l/k)*(r/p)^2 by ring]
    exact H.2.1.mul (IsSquare.sq _)
  · rw [zb,Q,P,show -(B d:ℚ)*(j*q^2)/(k*p^2)=(-(B d:ℚ)*j/k)*(q/p)^2 by ring]
    exact H.2.2.mul (IsSquare.sq _)

theorem no_split (d : Bool) (x : ℚ) : ¬Split d x := by
  apply no_split_of_predecessor _ x
  intro t ht
  obtain ⟨u,y,hu,_,hy,e⟩ := halve_split ht
  rcases classes hu hy with c|c
  · obtain ⟨p,q,r,P,Q,R⟩ := c
    norm_num only [Nat.cast_one,one_mul] at P Q R
    exact ⟨u,⟨hu,(isSquare_iff_exists_sq _).mpr ⟨p,P⟩,(isSquare_iff_exists_sq _).mpr ⟨q,Q⟩,
      (isSquare_iff_exists_sq _).mpr ⟨r,R⟩⟩,congrArg (dup _) e⟩
  · obtain ⟨z,hz,ez⟩ := translate hu c
    exact ⟨z,hz,congrArg (dup _) (ez.trans e)⟩

theorem no_upper (d : Bool) {x y : ℚ} (xp : 0<x) (curve : Curve d x y) : False := by
  have na : (A d:ℚ)<0 := by cases d <;> decide +kernel
  have nb : (B d:ℚ)<0 := by cases d <;> decide +kernel
  have yn : y≠0 := by
    have H : 0<y^2 := curve ▸ mul_pos (mul_pos xp (by linarith)) (by linarith)
    intro z; simp [z] at H
  obtain ⟨S,P,Q⟩ := dup_sq curve yn
  have nz : x^2-(A d:ℚ)*B d≠0 := by
    intro z
    have sq := (isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp z).symm⟩
    cases d <;> revert sq <;> decide +kernel
  have pos : 0<dup d x := S ▸ sq_pos_of_ne_zero (div_ne_zero nz (mul_ne_zero (by norm_num) yn))
  exact no_split d _ ⟨⟨pos,by linarith,by linarith⟩,(isSquare_iff_exists_sq _).mpr ⟨_,S⟩,
    (isSquare_iff_exists_sq _).mpr ⟨_,P⟩,(isSquare_iff_exists_sq _).mpr ⟨_,Q⟩⟩

end Circle34225Other.Descent
