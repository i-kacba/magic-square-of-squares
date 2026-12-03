import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Order-free height bounds for the two surviving phase rows. -/
namespace ThreePrimeResidual.Physical.Binary.Last

set_option maxHeartbeats 600000 in
private theorem scale {a b x y C D T : ℤ}
    (cp : x.natAbs.Coprime y.natAbs) (T0 : 0<T) (C0 : C≠0) (D0 : D≠0)
    (circle : T=C^2+D^2)
    (ha : T*a=x*(C^2-3*D^2)) (hb : T*b=T*y-4*C*D*x)
    (rel : C*T*y=D*(5*D^2-3*C^2)*x) :
    ∃ k : ℤ, k≠0 ∧ a^2+b^2<25*T^3 ∧ x^2+y^2<25*T^3 ∧
      k^2*(x^2+y^2)=C^2*T^2+D^2*(5*D^2-3*C^2)^2 := by
  obtain ⟨i,j,H⟩ := Int.isCoprime_iff_nat_coprime.mpr cp
  let k := i*(C*T)+j*(D*(5*D^2-3*C^2))
  have X : k*x=C*T := by dsimp [k]; linear_combination C*T*H-j*rel
  have Y : k*y=D*(5*D^2-3*C^2) := by dsimp [k]; linear_combination D*(5*D^2-3*C^2)*H+i*rel
  have a' : k*a=C*(C^2-3*D^2) := by
    apply mul_left_cancel₀ T0.ne'
    linear_combination k*ha+(C^2-3*D^2)*X
  have b' : k*b=D*(5*D^2-7*C^2) := by
    apply mul_left_cancel₀ T0.ne'
    linear_combination k*hb+T*Y-4*C*D*X
  have kn : k≠0 := by intro z; rw [z,zero_mul] at X; exact mul_ne_zero C0 T0.ne' X.symm
  have kl : 1≤k^2 := by
    rcases lt_or_gt_of_ne kn with n|p
    · nlinarith [mul_nonneg (show 0≤ -k-1 by omega) (show 0≤ -k+1 by omega)]
    · nlinarith [mul_nonneg (show 0≤k-1 by omega) (show 0≤k+1 by omega)]
  have pn : k^2*(a^2+b^2)=C^2*(C^2-3*D^2)^2+D^2*(5*D^2-7*C^2)^2 := by
    rw [show k^2*(a^2+b^2)=(k*a)^2+(k*b)^2 by ring,a',b']; ring
  have qn : k^2*(x^2+y^2)=C^2*T^2+D^2*(5*D^2-3*C^2)^2 := by
    rw [show k^2*(x^2+y^2)=(k*x)^2+(k*y)^2 by ring,X,Y]; ring
  have pi : 0 < 8*C^2*(3*C^4+4*C^2*D^2+17*D^4) := by
    have hc := sq_pos_of_ne_zero C0
    have hd := sq_pos_of_ne_zero D0
    positivity
  have qi : 0 < 8*C^2*(3*C^4+8*C^2*D^2+13*D^4) := by
    have hc := sq_pos_of_ne_zero C0
    have hd := sq_pos_of_ne_zero D0
    positivity
  have pn' : 25*T^3-k^2*(a^2+b^2)=8*C^2*(3*C^4+4*C^2*D^2+17*D^4) := by
    rw [pn,circle]; ring
  have qn' : 25*T^3-k^2*(x^2+y^2)=8*C^2*(3*C^4+8*C^2*D^2+13*D^4) := by
    rw [qn,circle]; ring
  exact ⟨k,kn,by nlinarith only [pn',pi,mul_le_mul_of_nonneg_right kl (add_nonneg (sq_nonneg a) (sq_nonneg b))],
    by nlinarith only [qn',qi,mul_le_mul_of_nonneg_right kl (add_nonneg (sq_nonneg x) (sq_nonneg y))],qn⟩

private theorem coordinates {P Q u : G} (pc : EFEComposite.Primitive Q)
    (ur : u.re≠0) (ui : u.im≠0) {b : ℤ} (sb : b=1 ∨ b= -1)
    (E : (Q+(b:G)*star Q)*u-(b:G)*Q*star u=star u*star P)
    (F : (2*P+(b:G)*star P)*u-(b:G)*P*star u=2*star u*star Q) :
    let C := if b=1 then u.re else u.im
    let D := if b=1 then u.im else u.re
    ∃ k : ℤ, k≠0 ∧ normZ P<25*(normZ u)^3 ∧ normZ Q<25*(normZ u)^3 ∧
      k^2*normZ Q=C^2*(normZ u)^2+D^2*(5*D^2-3*C^2)^2 := by
  have hp : 0<normZ u := by unfold normZ; nlinarith [sq_pos_of_ne_zero ur,sq_nonneg u.im]
  have er := congrArg Zsqrtd.re E; have ei := congrArg Zsqrtd.im E
  have fi := congrArg Zsqrtd.im F
  rcases sb with rfl|rfl <;>
    simp [Zsqrtd.re_add,Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.re_neg,
      Zsqrtd.im_add,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.im_star,Zsqrtd.im_neg] at er ei fi
  · apply scale pc hp ur ui rfl
    · change (u.re^2+u.im^2)*P.re=_
      linear_combination -u.re*er+u.im*ei
    · change (u.re^2+u.im^2)*P.im=(u.re^2+u.im^2)*Q.im-_
      linear_combination u.im*er+u.re*ei
    · change u.re*(u.re^2+u.im^2)*Q.im=_
      have half : 2*P.re*u.im+u.re*Q.im+Q.re*u.im=0 := by linarith only [fi]
      linear_combination 2*u.re*u.im*er-2*u.im^2*ei+(u.re^2+u.im^2)*half
  · simp only [show (-1:ℤ)≠1 by decide,if_false]
    rw [show normZ P=P.im^2+P.re^2 by unfold normZ; ring,show normZ Q=Q.im^2+Q.re^2 by unfold normZ; ring]
    apply scale pc.symm hp ui ur (by unfold normZ; ring)
    · change (u.re^2+u.im^2)*P.im=_
      linear_combination u.im*er+u.re*ei
    · change (u.re^2+u.im^2)*P.re=(u.re^2+u.im^2)*Q.re-_
      linear_combination -u.re*er+u.im*ei
    · change u.im*(u.re^2+u.im^2)*Q.re=_
      have half : 2*P.im*u.re+u.re*Q.im+Q.re*u.im=0 := by linarith only [fi]
      linear_combination -2*u.re*u.im*er-2*u.re^2*ei+(u.re^2+u.im^2)*half

/-- Both full blocks satisfy the strict height bound. The last identity is
the squared-coordinate formula for the primitive fourth power Q. -/
theorem height {P Q u : G} (pc : EFEComposite.Primitive Q)
    (ur : u.re≠0) (ui : u.im≠0) {b : ℤ} (sb : b=1 ∨ b= -1)
    (E : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P)
    (F : 2*P*u+(-b:G)*P*star u+(b:G)*star P*u=2*star u*star Q) :
    let C := if b=1 then u.re else u.im
    let D := if b=1 then u.im else u.re
    ∃ k : ℤ, k≠0 ∧ normZ P<25*(normZ u)^3 ∧ normZ Q<25*(normZ u)^3 ∧
      k^2*normZ Q=C^2*(normZ u)^2+D^2*(5*D^2-3*C^2)^2 := by
  apply coordinates pc ur ui sb
  · linear_combination E
  · linear_combination F

#print axioms height
end ThreePrimeResidual.Physical.Binary.Last

