import MagicSquareResearch.ThreePrimeBinaryNamed
import MagicSquareResearch.CollisionCurve

/-! The 123 form with a corner equal to the difference of the two edge phases. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

/-- A common rational radius cannot carry ordinate magnitudes u and 2u. -/
private theorem no_double {u s t m : ℚ} (hu : u≠0) (hm : m≠0)
    (S : s^2+u^2=m^2) (T : t^2+4*u^2=m^2) : False := by
  have E := MagicSquareCollisionCurve.zero_ordinate ((m/u)^2) (m*s*t/u^3) (by
    unfold MagicSquareCollisionCurve.OnCurve
    field_simp
    linear_combination (m^2-u^2)*T+t^2*S)
  have Z : s=0 ∨ t=0 := by
    rcases (div_eq_zero_iff.mp E) with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left hm)
      · exact Or.inr h
    · exact (pow_ne_zero _ hu h).elim
  rcases Z with z|z
  · rw [z] at S
    nlinarith only [S,T,sq_nonneg t,sq_pos_of_ne_zero hu]
  · rw [z] at T
    have H : IsSquare (3:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨s/u,by
      field_simp; nlinarith only [S,T]⟩
    norm_num at H

set_option maxHeartbeats 1500000 in
theorem double_triangle_excluded {A : Fin 3 → G} (B : Blocks A)
    (layout : let w := namedWord 5 A; Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)))
    (nz : offset (namedWord 5 A 0)≠0) : False := by
  let W := namedWord 5 A
  let L := total A
  have lp : 0<L := mul_pos (mul_pos (by have := B.big 0; omega) (by have := B.big 1; omega))
    (by have := B.big 2; omega)
  let U := W 2*star (W 3)
  let V := W 2*W 3
  have UV : U=(L:G)*W 0 := by
    change ((star (A 0))^2*(A 1*star (A 1))*(A 2)^2)*
      star ((star (A 0))^2*(A 1)^2*(A 2*star (A 2))) =
      ((total A):G)*((A 0*star (A 0))*(star (A 1))^2*(A 2)^2)
    simp only [total,Int.cast_mul,normZ_eq,Zsqrtd.norm_eq_mul_conj,star_mul,star_star,star_pow]
    ring
  have N (j) : normZ (W j)=L^2 := value_norm .. 
  have NU : U.re^2+U.im^2=(L^2)^2 := by change normZ U=_; simp [U,normZ_mul,normZ_star,N,pow_two]
  have NV : V.re^2+V.im^2=(L^2)^2 := by change normZ V=_; simp [V,normZ_mul,N,pow_two]
  have R : 2*U.re*U.im=L^2*offset (W 0) := by
    change _ = _ * ((W 0)^2).im
    have H := congrArg (fun z : G => (z^2).im) UV
    simp only [mul_pow,←Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.im_intCast,Zsqrtd.re_intCast,zero_mul,add_zero] at H
    have reim (q : G) : (q^2).im=2*q.re*q.im := by simp only [pow_two,Zsqrtd.im_mul]; ring
    rw [reim U] at H
    exact H
  have non : U.re≠0 ∧ U.im≠0 := by
    have h : 2*U.re*U.im≠0 := R ▸ mul_ne_zero (pow_ne_zero _ lp.ne') nz
    exact ⟨fun z => h (by rw [z]; ring),fun z => h (by rw [z]; ring)⟩
  have sum : L^2*(offset (W 2)+offset (W 3))=2*U.re*V.im := by
    have X := N 2; have Y := N 3
    change (W 2).re^2+(W 2).im^2=L^2 at X
    change (W 3).re^2+(W 3).im^2=L^2 at Y
    simp only [offset,pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul,U,V,Zsqrtd.re_star,Zsqrtd.im_star]
    linear_combination -2*(W 3).re*(W 3).im*X-2*(W 2).re*(W 2).im*Y
  have diff : L^2*(offset (W 2)-offset (W 3))=2*U.im*V.re := by
    have X := N 2; have Y := N 3
    change (W 2).re^2+(W 2).im^2=L^2 at X
    change (W 3).re^2+(W 3).im^2=L^2 at Y
    simp only [offset,pow_two,Zsqrtd.im_mul,Zsqrtd.re_mul,U,V,Zsqrtd.re_star,Zsqrtd.im_star]
    linear_combination 2*(W 3).re*(W 3).im*X-2*(W 2).re*(W 2).im*Y
  have alt : PM (2*offset (W 0)) (offset (W 2)+offset (W 3)) ∨
      PM (2*offset (W 0)) (offset (W 2)-offset (W 3)) := by
    obtain ⟨u,v,hu,hv,he,hf⟩ := layout
    change PM u (offset (W 0)) at hu
    change PM (offset (W 2)) (u+v) at he
    change PM (offset (W 3)) (u-v) at hf
    unfold PM at *; omega
  have obstruction (u s t v : ℤ) (u0 : u≠0) (A : s^2+u^2=(L^2)^2) (B : t^2+v^2=(L^2)^2)
      (K : 2*u=v ∨ 2*u= -v) : False := by
    apply no_double (u:=(u:ℚ)) (s:=(s:ℚ)) (t:=(t:ℚ)) (m:=((L^2:ℤ):ℚ))
    · exact_mod_cast u0
    · exact_mod_cast pow_ne_zero 2 lp.ne'
    · exact_mod_cast A
    · exact_mod_cast (show t^2+4*u^2=(L^2)^2 by rcases K with k|k <;> have h := congrArg (·^2) k <;> nlinarith only [h,B])
  rcases alt with (h|h)|(h|h)
  · apply obstruction U.im U.re V.re V.im non.2 NU NV (Or.inl ?_)
    apply (mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) non.1))
    linear_combination 2*R+L^2*h+sum
  · apply obstruction U.im U.re V.re V.im non.2 NU NV (Or.inr ?_)
    apply (mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) non.1))
    linear_combination 2*R+L^2*h-sum
  · apply obstruction U.re U.im V.im V.re non.1 (by linarith) (by linarith) (Or.inl ?_)
    apply (mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) non.2))
    linear_combination 2*R+L^2*h+diff
  · apply obstruction U.re U.im V.im V.re non.1 (by linarith) (by linarith) (Or.inr ?_)
    apply (mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) non.2))
    linear_combination 2*R+L^2*h-diff

#print axioms double_triangle_excluded
end ThreePrimeResidual.Physical.Binary
