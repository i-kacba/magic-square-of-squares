import MagicSquareResearch.ThreePrimeBinaryComparison

/-! The two signed equations in class 15 force the norm of the reduced
phase denominator to divide the leading nonzero coefficient. -/
namespace ThreePrimeResidual.Physical.Binary.CornerMixed

private def A (a b c d : ℤ) (u v : G) : G :=
  2*a*b*v^3 + b*c*u*v^2 + a*d*u^2*v + c*d*u^3
private def B (a b c d k : ℤ) (u v : G) : G :=
  2*a*c*v^3 + (3-2*k)*u*v^2 + a*c*u^2*v + d*b*u^3

private theorem product_identity {a b c d : ℤ} (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1)
    (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) (k : ℤ) (u v : G) :
    A a b c d u v*A a b c d v u - B a b c d k u v*B a b c d k v u =
    u*v*((2*k*b*d-2:G)*(u^4+v^4)+(6*(k-1)*a*c:G)*(u^3*v+u*v^3)+
      (1-(3-2*k)^2:G)*u^2*v^2) := by
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;>
    simp [A,B] <;> ring

set_option maxHeartbeats 900000 in
theorem impossible {P Q u : G} (nz : u≠0) (co : IsCoprime u (star u))
    (prim : EFEComposite.Primitive u) (big : 12<normZ u) (qr : Q.re≠0) (qi : Q.im≠0)
    {a b c d μ h : ℤ} (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1)
    (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) (bound : |μ*h|<6)
    (E : (a:G)*Q*star u+(b:G)*star Q*u+(c:G)*Q*u=(μ:G)*star u*star P)
    (F : (2*a:G)*P*star u+(c:G)*P*u+(d:G)*star P*u=(2*h:G)*star u*star Q) : False := by
  let v := star u
  let k := μ*h
  let L := 2*k*b*d-2
  let M := 6*(k-1)*a*c
  let N := 1-(3-2*k)^2
  have vn : v≠0 := by simpa [v] using nz
  have un : u*v≠0 := mul_ne_zero nz vn
  have qn : Q≠0 := by rintro rfl; exact qr rfl
  have e := congrArg star E
  simp only [star_add,star_mul,star_intCast,star_star] at e
  have g : A a b c d u v*Q + B a b c d k u v*star Q=0 := by
    dsimp [A,B,k,v]
    have a2 : (a:G)^2=1 := by rcases sa with rfl|rfl <;> norm_num
    have c2 : (c:G)^2=1 := by rcases sc with rfl|rfl <;> norm_num
    push_cast
    linear_combination (μ:G)*u*star u*F + (2*(a:G)*star u+(c:G)*u)*star u*e +
      (d:G)*u^2*E - 2*u*(star u)^2*star Q*a2 - u*(star u)^2*star Q*c2
  have gc := congrArg star g
  have js : star (A a b c d u v)=A a b c d v u := by simp [A,v,star_add,star_mul,star_pow] <;> ring
  have ks : star (B a b c d k u v)=B a b c d k v u := by simp [B,v,star_add,star_sub,star_mul,star_pow] <;> ring
  simp only [star_add,star_mul,star_star,star_zero,js,ks] at gc
  have same : A a b c d u v*A a b c d v u-B a b c d k u v*B a b c d k v u=0 := by
    apply mul_right_cancel₀ qn
    linear_combination A a b c d v u*g-B a b c d k u v*gc
  rw [product_identity sa sb sc sd] at same
  have poly : (L:G)*(u^4+v^4)+(M:G)*(u^3*v+u*v^3)+(N:G)*u^2*v^2=0 := by
    simpa [L,M,N] using (mul_eq_zero.mp same).resolve_left un
  have lead (j : ℕ) (n : ℤ) (w : G) (eq : (n:G)*v^j=u*w) (sm : |n|≤12) : n=0 := by
    have gd : u∣(n:G) := (co.pow_right (n:=j)).dvd_of_dvd_mul_right ⟨w,eq⟩
    have div := primitive_norm_dvd_integer prim gd
    by_contra nf
    have upper := Int.le_of_dvd (abs_pos.mpr nf) (div.trans (self_dvd_abs _))
    omega
  have kb : -5≤k ∧ k≤5 := by dsimp [k]; obtain ⟨l,r⟩ := abs_lt.mp bound; omega
  have l0 : L=0 := by
    apply lead 4 L (-(L*u^3+M*(u^2*v+v^3)+N*u*v^2))
    · linear_combination poly
    · apply abs_le.mpr
      rcases sb with rfl|rfl <;> rcases sd with rfl|rfl <;> simp [L,k] <;> omega
  have ksign : k=1 ∨ k= -1 := by
    rcases sb with rfl|rfl <;> rcases sd with rfl|rfl <;> simp [L] at l0 <;> omega
  have inner : (M:G)*(u^2+v^2)+N*u*v=0 := by
    rw [l0,Int.cast_zero,zero_mul,zero_add] at poly
    apply mul_left_cancel₀ un
    linear_combination poly
  have m0 : M=0 := by
    apply lead 2 M (-(M*u+N*v))
    · linear_combination inner
    · rcases sa with rfl|rfl <;> rcases sc with rfl|rfl <;> rcases ksign with key|key <;> norm_num [M,key]
  have k1 : k=1 := by
    rcases sa with rfl|rfl <;> rcases sc with rfl|rfl <;> simp [M] at m0 <;> omega
  have db : d=b := by
    rcases sb with rfl|rfl <;> rcases sd with rfl|rfl <;> first | rfl | (norm_num [L,k1] at l0)
  have ab : A a b c d u v=(b*c:G)*B a b c d k u v := by
    rw [db,k1]; rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;> simp [A,B] <;> ring <;> simp
  have axis : (b*c:G)*Q+star Q≠0 := by
    intro eq
    have re := congrArg Zsqrtd.re eq
    have im := congrArg Zsqrtd.im eq
    rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;>
      simp [Zsqrtd.re_add,Zsqrtd.im_add] at re im <;> omega
  have zero : B a b c d k u v=0 := by
    apply (mul_eq_zero.mp (show B a b c d k u v*((b*c:G)*Q+star Q)=0 by
      rw [ab] at g; linear_combination g)).resolve_right axis
  have final : 2*a*c=0 := by
    apply lead 3 (2*a*c) (-((3-2*k)*v^2+(a:G)*c*u*v+(d:G)*b*u^2))
    · unfold B at zero; push_cast; linear_combination zero
    · rcases sa with rfl|rfl <;> rcases sc with rfl|rfl <;> decide
  rcases sa with rfl|rfl <;> rcases sc with rfl|rfl <;> norm_num at final

#print axioms impossible
end ThreePrimeResidual.Physical.Binary.CornerMixed
