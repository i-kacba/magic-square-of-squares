import MagicSquareResearch.ThreePrimeBinaryEdgeSigns

/-! Division-free elimination of the mixed and repaired sign rows. -/
namespace ThreePrimeResidual.Physical.Binary.Last

private def LHS (b c d : ℤ) (u v : G) : G :=
  d*u^3+c*d*u^2*v+2*b*u*v^2+b*c*v^3

private def RHS (b c d k : ℤ) (u v : G) : G :=
  b*d*u^3+2*c*u^2*v+(3-2*k)*u*v^2+c*v^3

private theorem determinant {b c d : ℤ} (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1)
    (sd : d=1 ∨ d= -1) (k : ℤ) (u v : G) :
    LHS b c d u v*LHS b c d v u - RHS b c d k u v*RHS b c d k v u =
    u*v*((2*k*b*d-2:G)*(u^4+v^4)+(6*(k-1)*c:G)*(u^3*v+u*v^3)+
      (1-(3-2*k)^2:G)*u^2*v^2) := by
  rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;>
    simp [LHS,RHS] <;> ring

private theorem small_coefficients {k b c d : ℤ} (kb : -5≤k ∧ k≤5)
    (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1) :
    |2*k*b*d-2|≤12 ∧ (2*k*b*d-2=0 → |6*(k-1)*c|≤12) ∧
      (2*k*b*d-2=0 → 6*(k-1)*c=0 → k=1 ∧ d=b) := by
  obtain ⟨kl,ku⟩ := kb
  interval_cases k <;> rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;> decide

set_option maxHeartbeats 600000 in
private theorem product_one {P Q u : G} (nz : u≠0) (co : IsCoprime u (star u))
    (prim : EFEComposite.Primitive u) (big : 12<normZ u) (qn : Q≠0)
    {b c d μ h : ℤ} (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (bound : |μ*h|<6)
    (E : Q*u+(b:G)*star Q*u+(c:G)*Q*star u=(μ:G)*star u*star P)
    (F : 2*P*u+(c:G)*P*star u+(d:G)*star P*u=(2*h:G)*star u*star Q) :
    μ*h=1 ∧ d=b := by
  let v := star u
  let k := μ*h
  let L := 2*k*b*d-2
  let M := 6*(k-1)*c
  let N := 1-(3-2*k)^2
  have vn : v≠0 := by simpa [v] using nz
  have un : u*v≠0 := mul_ne_zero nz vn
  have e := congrArg star E
  simp only [star_add,star_mul,star_intCast,star_star] at e
  have g : LHS b c d u v*Q + RHS b c d k u v*star Q=0 := by
    dsimp [LHS,RHS,k,v]
    have c2 : (c:G)^2=1 := by rcases sc with rfl|rfl <;> norm_num
    push_cast
    linear_combination (μ:G)*u*star u*F + (2*u+(c:G)*star u)*star u*e +
      (d:G)*u^2*E - u*(star u)^2*star Q*c2
  have gc := congrArg star g
  have js : star (LHS b c d u v)=LHS b c d v u := by simp [LHS,v,star_add,star_mul,star_pow] <;> ring
  have ks : star (RHS b c d k u v)=RHS b c d k v u := by simp [RHS,v,star_add,star_sub,star_mul,star_pow] <;> ring
  simp only [star_add,star_mul,star_star,star_zero,js,ks] at gc
  have same : LHS b c d u v*LHS b c d v u-RHS b c d k u v*RHS b c d k v u=0 := by
    apply mul_right_cancel₀ qn
    linear_combination LHS b c d v u*g-RHS b c d k u v*gc
  rw [determinant sb sc sd] at same
  have poly : (L:G)*(u^4+v^4)+(M:G)*(u^3*v+u*v^3)+(N:G)*u^2*v^2=0 := by
    simpa [L,M,N] using (mul_eq_zero.mp same).resolve_left un
  have lead (j : ℕ) (n : ℤ) (w : G) (eq : (n:G)*v^j=u*w) (sm : |n|≤12) : n=0 := by
    have gd : u∣(n:G) := (co.pow_right (n:=j)).dvd_of_dvd_mul_right ⟨w,eq⟩
    have div := primitive_norm_dvd_integer prim gd
    by_contra nf
    have upper := Int.le_of_dvd (abs_pos.mpr nf) (div.trans (self_dvd_abs _))
    omega
  have kb : -5≤k ∧ k≤5 := by dsimp [k]; obtain ⟨l,r⟩ := abs_lt.mp bound; omega
  obtain ⟨lb,mb,done⟩ := small_coefficients kb sb sc sd
  have l0 : L=0 := by
    apply lead 4 L (-(L*u^3+M*(u^2*v+v^3)+N*u*v^2))
    · linear_combination poly
    · exact lb
  have inner : (M:G)*(u^2+v^2)+N*u*v=0 := by
    rw [l0,Int.cast_zero,zero_mul,zero_add] at poly
    apply mul_left_cancel₀ un
    linear_combination poly
  have m0 : M=0 := by
    apply lead 2 M (-(M*u+N*v))
    · linear_combination inner
    · exact mb l0
  exact done l0 m0

/-- Only the real and imaginary rows of Schwarz §16 survive. The product
bound already includes the repaired row and every assignment of the norms. -/
theorem phase_cases {P Q u : G} (nz : u≠0) (co : IsCoprime u (star u))
    (prim : EFEComposite.Primitive u) (big : 12<normZ u) (qn : Q≠0)
    (p8 : AtEight P 1) (q8 : AtEight Q 1) (u8 : AtEight (u^2) 1) (s8 : AtEight (u*star u) 1)
    {b c d μ h : ℤ} (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (bound : |μ*h|<6)
    (E : Q*u+(b:G)*star Q*u+(c:G)*Q*star u=(μ:G)*star u*star P)
    (F : 2*P*u+(c:G)*P*star u+(d:G)*star P*u=(2*h:G)*star u*star Q) :
    μ=1 ∧ h=1 ∧ d=b ∧ c= -b := by
  obtain ⟨k,db⟩ := product_one nz co prim big qn sb sc sd bound E F
  subst d
  have f : (2:G)*P*u^2+(c:G)*P*(u*star u)+(b:G)*star P*u^2=
      ((2*h:ℤ):G)*(u*star u)*star Q := by
    push_cast
    linear_combination u*F
  have cf := ((((AtEight.cast' 2).mul p8).mul u8).add (((AtEight.cast' c).mul p8).mul s8)).add
    (((AtEight.cast' b).mul p8.starred).mul u8)
  have cg := (((AtEight.cast' (2*h)).mul s8).mul q8.starred)
  have mod : (2+c+b)%8=(2*h)%8 := by
    have H := cf.1.symm.trans ((congrArg (fun z : G => (z.re:ZMod 8)) f).trans cg.1)
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by simpa only [mul_one] using H)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;>
      first | exact ⟨rfl,rfl,rfl,rfl⟩ | exact False.elim (by omega)

#print axioms phase_cases
end ThreePrimeResidual.Physical.Binary.Last

