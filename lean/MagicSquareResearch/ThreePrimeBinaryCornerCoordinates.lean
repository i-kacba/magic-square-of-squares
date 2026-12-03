import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Rational half-angle coordinates in the two 111 alignments. -/
namespace ThreePrimeResidual.Physical.Binary

def CornerSystem (a b c d t A B X Y : ℚ) :=
  let I := 1+t^2; let U := 1-t^2; let V := 2*t
  let m := c-a-b; let h := d+a-b
  (-m)*I*A+((c-b)*U-a*I)*X+(c+b)*V*Y=0 ∧
  m*I*B+(c-b)*V*X+(-(c+b)*U-a*I)*Y=0 ∧
  ((d-b)*U+a*I)*A+(d+b)*V*B-h*I*X=0 ∧
  (d-b)*V*A+(a*I-(d+b)*U)*B+h*I*Y=0

theorem corner_coordinates {P Q W : G} {a b c d L : ℤ} (wc : W.re≠0) (ws : W.im≠0)
    (circle : W.re^2+W.im^2=L^2)
    (E : (c:G)*star Q*W^2-(a:G)*Q*(L:G)^2-(b:G)*Q*W^2=((c-a-b:ℤ):G)*(L:G)^2*star P)
    (F : (d:G)*star P*W^2+(a:G)*P*(L:G)^2-(b:G)*P*W^2=((d+a-b:ℤ):G)*(L:G)^2*star Q) :
    ∃ t k : ℚ, t≠0 ∧ k^2=1+t^2 ∧ CornerSystem a b c d t P.re P.im Q.re Q.im := by
  let t : ℚ := (W.im:ℚ)/W.re
  let k : ℚ := (L:ℚ)/W.re
  have C : (W.re:ℚ)≠0 := by exact_mod_cast wc
  have S : (W.im:ℚ)≠0 := by exact_mod_cast ws
  have circ : (W.re:ℚ)^2+(W.im:ℚ)^2=(L:ℚ)^2 := by exact_mod_cast circle
  refine ⟨t,k,div_ne_zero S C,?_,?_⟩
  · dsimp [k,t]; field_simp; linear_combination -circ
  have E1 := congrArg Zsqrtd.re E
  have E2 := congrArg Zsqrtd.im E
  have F1 := congrArg Zsqrtd.re F
  have F2 := congrArg Zsqrtd.im F
  simp only [pow_two,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,
    Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    zero_mul,mul_zero,zero_add,add_zero] at E1 E2 F1 F2
  have H (v1 v2 v3 v4 : ℤ) (rel : v1*L^2+v2*(W.re^2-W.im^2)+v3*(2*W.re*W.im)+v4*L^2=0) :
      (v1:ℚ)*(1+t^2)+v2*(1-t^2)+v3*(2*t)+v4*(1+t^2)=0 := by
    have I : (((v1:ℚ)+v4)*(L:ℚ)^2+v2*((W.re:ℚ)^2-(W.im:ℚ)^2)+v3*(2*(W.re:ℚ)*W.im))=0 := by
      exact_mod_cast (show (v1+v4)*L^2+v2*(W.re^2-W.im^2)+v3*(2*W.re*W.im)=0 by linear_combination rel)
    dsimp [t]; field_simp
    linear_combination I+((v1:ℚ)+v4)*circ
  obtain ⟨h1,h2,h3,h4⟩ :
    ((-(c-a-b)*P.re)*L^2+((c-b)*Q.re)*(W.re^2-W.im^2)+((c+b)*Q.im)*(2*W.re*W.im)+(-a*Q.re)*L^2=0) ∧
    (((c-a-b)*P.im)*L^2+(-(c+b)*Q.im)*(W.re^2-W.im^2)+((c-b)*Q.re)*(2*W.re*W.im)+(-a*Q.im)*L^2=0) ∧
    ((a*P.re)*L^2+((d-b)*P.re)*(W.re^2-W.im^2)+((d+b)*P.im)*(2*W.re*W.im)+(-(d+a-b)*Q.re)*L^2=0) ∧
    ((a*P.im)*L^2+(-(d+b)*P.im)*(W.re^2-W.im^2)+((d-b)*P.re)*(2*W.re*W.im)+((d+a-b)*Q.im)*L^2=0) := by
    exact ⟨by linear_combination E1,by linear_combination E2,by linear_combination F1,by linear_combination F2⟩
  have J1 := H _ _ _ _ h1; have J2 := H _ _ _ _ h2
  have J3 := H _ _ _ _ h3; have J4 := H _ _ _ _ h4
  push_cast at J1 J2 J3 J4
  exact ⟨by linear_combination J1,by linear_combination J2,by linear_combination J3,by linear_combination J4⟩

#print axioms corner_coordinates
end ThreePrimeResidual.Physical.Binary
