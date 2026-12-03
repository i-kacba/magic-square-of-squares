import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The exact cubic on the third block coming from the aligned class 17 rows. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite

/-- The two sign choices in the original coordinates of Q. -/
def cubic (b : ℤ) (u : G) : G :=
  let v := star u
  if b=1 then v^3-u*(u-v)^2 else u^3+2*u^2*v+u*v^2+v^3

private theorem scale_dvd_five {C D T k : ℤ} (cp : IsCoprime C D)
    (circle : T=C^2+D^2) (odd : Odd T)
    (kx : k ∣ C*T) (ky : k ∣ D*(5*D^2-3*C^2)) : k∣5 := by
  let S := 5*D^2-3*C^2
  have dt : IsCoprime D T := by
    obtain ⟨a,b,e⟩ := cp.symm.pow_right (n:=2)
    exact ⟨a-b*D,b,by linear_combination e+b*circle⟩
  have jd := (cp.mul_left dt.symm).of_isCoprime_of_dvd_left kx
  have ds : k∣S := jd.dvd_of_dvd_mul_left ky
  have ts : IsCoprime T S := by
    have H := ((Int.isCoprime_two_right.mpr odd).pow_right (n:=3)).mul_right
      (dt.symm.pow_right (n:=2))
    obtain ⟨a,b,e⟩ := H
    exact ⟨a+3*b,b,by dsimp [S]; linear_combination e+3*b*circle⟩
  have jc := (ts.symm.of_isCoprime_of_dvd_left ds).dvd_of_dvd_mul_right kx
  have d5 : k∣5*D^2 := by
    have e : S+3*C^2=5*D^2 := by dsimp [S]; ring
    exact e ▸ dvd_add ds (dvd_mul_of_dvd_right (jc.trans (dvd_pow_self _ (by decide : 2≠0))) 3)
  exact (jd.pow_right (n:=2)).dvd_of_dvd_mul_right d5

private theorem scale {x y C D T : ℤ} (cp : EFEComposite.Primitive (⟨x,y⟩ : G))
    (prim : IsCoprime C D) (odd : Odd T) (circle : T=C^2+D^2)
    (rel : C*T*y=D*(5*D^2-3*C^2)*x) :
    ∃ k : ℤ, k∣5 ∧ k*x=C*T ∧ k*y=D*(5*D^2-3*C^2) := by
  obtain ⟨i,j,H⟩ := Int.isCoprime_iff_nat_coprime.mpr cp
  let k := i*(C*T)+j*(D*(5*D^2-3*C^2))
  have X : k*x=C*T := by dsimp [k]; linear_combination C*T*H-j*rel
  have Y : k*y=D*(5*D^2-3*C^2) := by dsimp [k]; linear_combination D*(5*D^2-3*C^2)*H+i*rel
  exact ⟨k,scale_dvd_five prim circle odd ⟨x,X.symm⟩ ⟨y,Y.symm⟩,X,Y⟩

set_option maxHeartbeats 600000 in
/-- The primitive Q term is an exact integral divisor of the indicated
cubic. The scalar is a signed divisor of five in either orientation. -/
theorem exact_lift {P Q u : G} (qp : EFEComposite.Primitive Q)
    (up : EFEComposite.Primitive u) (odd : Odd (normZ u)) {b : ℤ} (sb : b=1 ∨ b= -1)
    (E : Q*u+(b:G)*star Q*u+(-b:G)*Q*star u=star u*star P)
    (F : 2*P*u+(-b:G)*P*star u+(b:G)*star P*u=2*star u*star Q) :
    ∃ j : ℤ, j∣5 ∧ (j:G)*Q=cubic b u := by
  have e : (Q+(b:G)*star Q)*u-(b:G)*Q*star u=star u*star P := by linear_combination E
  have f : (2*P+(b:G)*star P)*u-(b:G)*P*star u=2*star u*star Q := by linear_combination F
  have er := congrArg Zsqrtd.re e
  have ei := congrArg Zsqrtd.im e
  have fi := congrArg Zsqrtd.im f
  have ci : IsCoprime u.re u.im := Int.isCoprime_iff_nat_coprime.mpr up
  rcases sb with rfl|rfl <;>
    simp [Zsqrtd.re_add,Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.re_neg,
      Zsqrtd.im_add,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.im_star,Zsqrtd.im_neg] at er ei fi
  · have rel : u.re*(normZ u)*Q.im=u.im*(5*u.im^2-3*u.re^2)*Q.re := by
      change u.re*(u.re^2+u.im^2)*Q.im=_
      have half : 2*P.re*u.im+u.re*Q.im+Q.re*u.im=0 := by linarith only [fi]
      linear_combination 2*u.re*u.im*er-2*u.im^2*ei+(u.re^2+u.im^2)*half
    obtain ⟨j,J,X,Y⟩ := scale qp ci odd rfl rel
    refine ⟨j,J,?_⟩
    ext
    · simp [cubic,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sub,Zsqrtd.im_sub,pow_succ,normZ] at X ⊢
      linear_combination X
    · simp [cubic,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sub,Zsqrtd.im_sub,pow_succ]
      linear_combination Y
  · have rel : u.im*(normZ u)*Q.re=u.re*(5*u.re^2-3*u.im^2)*Q.im := by
      change u.im*(u.re^2+u.im^2)*Q.re=_
      have half : 2*P.im*u.re+u.re*Q.im+Q.re*u.im=0 := by linarith only [fi]
      linear_combination -2*u.re*u.im*er-2*u.re^2*ei+(u.re^2+u.im^2)*half
    obtain ⟨j,J,X,Y⟩ := scale qp.symm ci.symm odd (by unfold normZ; ring) rel
    refine ⟨j,J,?_⟩
    ext
    · simp [cubic,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.im_mul,pow_succ]
      linear_combination Y
    · simp [cubic,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,pow_succ,normZ] at X ⊢
      linear_combination X

#print axioms exact_lift
end ThreePrimeResidual.Physical.Binary.Last.Composite
