import MagicSquareResearch.ThreePrimeBinaryPhysical
import MagicSquareResearch.CollisionCurve

/-! Block order comparisons for the one-full-row classes. -/
namespace ThreePrimeResidual.Physical.Binary

/-- Two square hypotenuses with the same leg and the other legs in ratio three
would give a non-torsion affine ordinate on the existing collision curve. -/
theorem simultaneous {x y a b : ℚ} (X : x≠0) (Y : y≠0)
    (A : x^2+y^2=a^2) (B : x^2+9*y^2=b^2) : False := by
  let t := (x/y)^2
  let v := (x/y)*(a/y)*(b/y)
  have tp : 0<t := sq_pos_of_ne_zero (div_ne_zero X Y)
  have ap : a≠0 := by intro h; rw [h] at A; nlinarith [sq_pos_of_ne_zero X,sq_nonneg y]
  have bp : b≠0 := by intro h; rw [h] at B; nlinarith [sq_pos_of_ne_zero X,sq_nonneg y]
  have vp : v≠0 := mul_ne_zero (mul_ne_zero (div_ne_zero X Y) (div_ne_zero ap Y)) (div_ne_zero bp Y)
  have circ : v^2=t*(t+1)*(t+9) := by
    dsimp [t,v]
    field_simp
    linear_combination -b^2*A-(x^2+y^2)*B
  have z := MagicSquareCollisionCurve.zero_ordinate ((t+10+9/t)/4) (v*(t^2-9)/(8*t^2)) (by
    unfold MagicSquareCollisionCurve.OnCurve
    rw [div_pow,mul_pow,circ]
    field_simp
    ring)
  have f : t^2-9=0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right (by positivity))).resolve_left vp
  have eq : t=3 := by nlinarith [sq_nonneg (t-3)]
  have bad : IsSquare (3:ℚ) := (isSquare_iff_exists_sq _).mpr ⟨x/y,eq.symm⟩
  norm_num at bad

private theorem normCast (z : G) : (normZ z:G)=z*star z := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]

theorem cop_gauss {a b : G} (h : (normZ a).natAbs.Coprime (normZ b).natAbs) : IsCoprime a b := by
  have hr := Int.isCoprime_iff_nat_coprime.mpr h
  have C := hr.map (Int.castRingHom G)
  change IsCoprime (normZ a:G) (normZ b:G) at C
  rw [normCast,normCast] at C
  exact C.of_mul_left_left.of_mul_right_left

theorem cop_conj {z : G} (primitive : EFEComposite.Primitive z) (odd : Odd (normZ z)) :
    IsCoprime z (star z) := by
  rw [←isRelPrime_iff_isCoprime]
  intro d h k
  let I : G := ⟨0,1⟩
  have r : d∣(2:G)*(z.re:G) := by
    have H : z+star z=(2:G)*(z.re:G) := by ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring1
    exact H ▸ dvd_add h k
  have i : d∣(2:G)*(z.im:G) := by
    have H : (z-star z)*(-I)=(2:G)*(z.im:G) := by
      ext <;> simp [I,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring1
    exact H ▸ dvd_mul_of_dvd_left (dvd_sub h k) _
  obtain ⟨u,v,bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (show Int.gcd z.re z.im=1 from primitive)
  have two : d∣2 := by
    have e : (2:G)*(z.re:G)*(u:G)+(2:G)*(z.im:G)*(v:G)=2 := by
      have q : (u:G)*(z.re:G)+(v:G)*(z.im:G)=1 := by exact_mod_cast bez
      linear_combination 2*q
    exact e ▸ dvd_add (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left i _)
  have dn : d∣(normZ z:G) := by rw [normCast]; exact dvd_mul_of_dvd_left h _
  have K : IsCoprime (2:G) (normZ z:G) := (Int.isCoprime_two_right.mpr odd).symm.map (Int.castRingHom G)
  exact K.isRelPrime two dn

private theorem odd_square_eight {n : ℤ} (h : Odd n) : n^2%8=1 := by
  obtain ⟨k,K⟩ := h
  have E : n^2=8*(k*(k+1)/2)+1 := by
    have ev := Int.even_mul_succ_self k
    obtain ⟨x,hx⟩ := ev
    rw [K]; have q : k*(k+1)/2=x := by omega
    rw [q]; nlinarith
  omega

/-- If a block square divides a genuinely skew signed sum of conjugates,
its norm is strictly below the modulus of that one-sided word. -/
theorem skew_comparison {g z : G} {T S : ℤ} (t : 0<T) (s : 0<S) (to_ : Odd T) (so : Odd S)
    (nt : normZ g=T^2) (ns : normZ z=S^2) (re : z.re≠0) (im : z.im≠0)
    (d : g∣2*z+star z ∨ g∣2*z-star z) : T<S := by
  have limit {u v : ℤ} (un : u≠0) (vn : v≠0) (circle : u^2+v^2=S^2)
      (div : T^2∣u^2+9*v^2) : T<S := by
    by_contra! h
    obtain ⟨k,K⟩ := div
    have kp : 0<k := by
      by_contra! neg
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) neg
      nlinarith [sq_pos_of_ne_zero un,sq_nonneg v]
    have kl : k<9 := by
      by_contra! bad
      have tt : S^2≤T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤T+S)]
      have := mul_le_mul_of_nonneg_left bad (sq_nonneg T)
      nlinarith only [K,circle,sq_pos_of_ne_zero un,tt,this]
    have modEq : k%8=1 := by
      have ee : u^2+9*v^2=S^2+8*v^2 := by linarith
      rw [ee] at K
      have H := congrArg (·%8) K
      have P := odd_square_eight to_
      have Q := odd_square_eight so
      simpa [Int.add_emod,Int.mul_emod,P,Q] using H.symm
    have k1 : k=1 := by omega
    apply simultaneous (x:=(u:ℚ)) (y:=(v:ℚ)) (a:=(S:ℚ)) (b:=(T:ℚ))
    · exact_mod_cast un
    · exact_mod_cast vn
    · exact_mod_cast circle
    · exact_mod_cast (show u^2+9*v^2=T^2 by simpa [k1] using K)
  change z.re^2+z.im^2=S^2 at ns
  have Nd {g z : G} (d : g∣z) : normZ g∣normZ z := by
    obtain ⟨v,rfl⟩ := d; rw [normZ_mul]; exact dvd_mul_right ..
  rcases d with d|d
  · have D := Nd d
    rw [nt] at D
    apply limit im re (by linarith)
    convert D using 1
    simp [normZ,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  · have D := Nd d
    rw [nt] at D
    apply limit re im ns
    convert D using 1
    simp [normZ,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring

/-- A primitive odd divisor of an axis-parallel sum contributes its full
norm to that integer coordinate. -/
theorem axis_comparison {g z : G} {T S : ℤ} (t : 0<T) (s : 0<S) (to_ : Odd T)
    (pg : EFEComposite.Primitive g) (nt : normZ g=T^2) (ns : normZ z=S^2)
    (re : z.re≠0) (im : z.im≠0) (d : g∣z+star z ∨ g∣z-star z) : T^2<S := by
  have limit (x y : ℤ) (nz : x≠0) (ny : y≠0) (circle : x^2+y^2=S^2)
      (D : g∣((2*x:ℤ):G)) : T^2<S := by
    have H := primitive_norm_dvd_integer pg D
    rw [nt] at H
    have dv := (Int.isCoprime_two_right.mpr (show Odd (T^2) from to_.pow)).dvd_of_dvd_mul_left H
    have low := Int.le_of_dvd (abs_pos.mpr nz) (show T^2∣|x| by rwa [dvd_abs])
    have cap : |x|<S := by nlinarith only [circle,sq_abs x,abs_nonneg x,sq_pos_of_ne_zero ny,s]
    exact low.trans_lt cap
  change z.re^2+z.im^2=S^2 at ns
  rcases d with d|d
  · apply limit z.re z.im re im ns
    convert d using 1
    ext <;> simp [Zsqrtd.re_add,Zsqrtd.im_add] <;> ring1
  · let I : G := ⟨0,1⟩
    apply limit z.im z.re im re (by linarith)
    have D := dvd_mul_of_dvd_left d (-I)
    convert D using 1
    ext <;> simp [I,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring1

def signI (b : Bool) : ℤ := if b then -1 else 1

/-- At the conjugate of the common extreme orientation the balanced term
and all three conjugated terms vanish. The two remaining projections must
therefore cancel modulo the Gaussian square. -/
theorem local_cancellation {a b c d t : G} (ba : IsCoprime (star b) a) (bb : IsCoprime (star b) b)
    {u v w : ℤ} (rel : u*offset (a*b^2*c)+v*offset (a*b^2*d)+w*offset (a*(b*star b)*t)=0) :
    (star b)^2 ∣ (u:G)*c^2+(v:G)*d^2 := by
  let H : G := (u:G)*(a*b^2*c)^2+(v:G)*(a*b^2*d)^2+(w:G)*(a*(b*star b)*t)^2
  have real : H.im=0 := by
    simpa only [H,Zsqrtd.im_add,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero,offset] using rel
  have Hstar : star H=H := by ext <;> simp [Zsqrtd.im_star,Zsqrtd.re_star,real]
  let g := (star b)^2
  have sh : g∣H := by
    rw [←Hstar]
    refine ⟨(u:G)*(star a)^2*(star b)^2*(star c)^2+
      (v:G)*(star a)^2*(star b)^2*(star d)^2+(w:G)*(star a)^2*b^2*(star t)^2,?_⟩
    simp [H,g,star_mul,star_pow,star_add]
    ring
  have last : g∣(w:G)*(a*(b*star b)*t)^2 := ⟨(w:G)*(a*b*t)^2,by dsimp [g]; ring⟩
  have sub := dvd_sub sh last
  have E : H-(w:G)*(a*(b*star b)*t)^2=(a^2*b^4)*((u:G)*c^2+(v:G)*d^2) := by dsimp [H]; ring
  rw [E] at sub
  exact ((ba.pow_left.pow_right).mul_right (bb.pow_left.pow_right)).dvd_of_dvd_mul_left sub

/-- The two unequal digits leave either conjugate second powers or conjugate
fourth powers after cancellation of their common block factor. -/
private theorem strip {g C : G} (cop : IsCoprime g C) (cop' : IsCoprime g (star C))
    {u v : ℤ} {i j : Digit} (ne : i≠j) (D : g∣(u:G)*(part C i)^2+(v:G)*(part C j)^2) :
    ∃ b : Bool, let z := (side b C)^(if i=1 ∨ j=1 then 2 else 4 : ℕ)
                g∣(u:G)*z+(v:G)*star z := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first
    | refine ⟨false,?_⟩; simpa [part,side,star_pow,←pow_mul] using D
    | refine ⟨true,?_⟩; simpa [part,side,star_pow,←pow_mul] using D
    | refine ⟨false,?_⟩; apply (cop.pow_right (n:=2)).dvd_of_dvd_mul_left; convert D using 1 <;> simp [part,side,star_pow] <;> ring1
    | refine ⟨true,?_⟩; apply (cop.pow_right (n:=2)).dvd_of_dvd_mul_left; convert D using 1 <;> simp [part,side,star_pow] <;> ring1
    | refine ⟨false,?_⟩; apply (cop'.pow_right (n:=2)).dvd_of_dvd_mul_left; convert D using 1 <;> simp [part,side,star_pow] <;> ring1
    | refine ⟨true,?_⟩; apply (cop'.pow_right (n:=2)).dvd_of_dvd_mul_left; convert D using 1 <;> simp [part,side,star_pow] <;> ring1

/-- Both prime-power exponents and both possible assignments of the full
block are permitted. A skew comparison has coefficient magnitudes 2 and 1. -/
theorem compare_digits {g C : G} {T : ℤ} (t : 0<T) (oT : Odd T)
    (pg : EFEComposite.Primitive g) (nt : normZ g=T^2) (pC : EFEComposite.Primitive C)
    (co : Odd (normZ C)) (cb : 1<normZ C) (cop : IsCoprime g C) (cop' : IsCoprime g (star C))
    (skew : Bool) (x y : Bool) {i j : Digit} (ne : i≠j)
    (D : g∣((signI x*(if skew then 2 else 1):ℤ):G)*(part C i)^2+
      (signI y:G)*(part C j)^2) :
    (if skew then T else T^2) < (if i=1 ∨ j=1 then normZ C else (normZ C)^2) := by
  obtain ⟨b,h⟩ := strip cop cop' ne D
  let S := if i=1 ∨ j=1 then normZ C else (normZ C)^2
  let z := (side b C)^(if i=1 ∨ j=1 then 2 else 4 : ℕ)
  have so : Odd S := by dsimp [S]; split <;> first | exact co | exact co.pow
  have sp : 0<S := by dsimp [S]; split <;> positivity <;> omega
  have ns : normZ z=S^2 := by dsimp [z,S]; rw [normZ_pow,side_norm]; split <;> ring1
  have both := EFEComposite.pow_off_axes (side_primitive pC b) (by rwa [side_norm])
    (by rwa [side_norm]) (n:=(if i=1 ∨ j=1 then 2 else 4)) (by split <;> decide)
  change g∣((signI x*(if skew then 2 else 1):ℤ):G)*z+(signI y:G)*star z at h
  cases skew
  · apply axis_comparison t sp oT pg nt ns both.1 both.2
    cases x <;> cases y <;> simp [signI] at h <;> first
      | exact Or.inl h | exact Or.inr (by simpa [sub_eq_add_neg] using h)
      | right; convert dvd_neg.mpr h using 1 <;> ring1
      | left; convert dvd_neg.mpr h using 1 <;> ring1
  · apply skew_comparison t sp oT so nt ns both.1 both.2
    cases x <;> cases y <;> simp [signI] at h <;> first
      | exact Or.inl h | exact Or.inr (by simpa [sub_eq_add_neg] using h)
      | right; convert dvd_neg.mpr h using 1 <;> ring1
      | left; convert dvd_neg.mpr h using 1 <;> ring1

#print axioms compare_digits
#print axioms simultaneous
#print axioms skew_comparison
end ThreePrimeResidual.Physical.Binary
