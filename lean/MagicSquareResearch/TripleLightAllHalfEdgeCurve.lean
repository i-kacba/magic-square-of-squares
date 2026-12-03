import MagicSquareResearch.TripleLightSixAllHalfEdge

/-! Division-free elimination and exact signed reconstruction for an all-half
heavy edge. The two retained Gaussian generators can have composite norms. -/
namespace MagicSquareCenter.TripleLightAllHalfEdge

open ThreePrimeResidual
open MagicSquareCenter.TripleLightSixAllHalf (lightWord heavyWord edgeKernel otherEdge)
open ThreePrimeResidual.SharedEdge.Balanced (Sign sign_mul)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

def SignedFit (P Q R : G) (s t u v : ℤ) : Prop :=
  s*offset (lightWord P Q R)+t*offset (lightWord Q P R)=u*offset (lightWord R P Q) ∧
  v*offset (heavyWord P Q R)=s*offset (lightWord P Q R)-t*offset (lightWord Q P R)

def cornerScale (P Q : G) : ℤ := (normZ P*normZ Q)^4

def difference (P Q : G) (s t : ℤ) : G := (s:G)*(star P*Q)^8-(t:G)*(P*star Q)^8

def realMoment (P Q : G) (s t u : ℤ) : ℤ :=
  ((P*Q)^8*star (edgeKernel P Q s t u)).re

def imagMoment (P Q : G) (s t u : ℤ) : ℤ :=
  (difference P Q s t * star (edgeKernel P Q s t u)).im

def discriminant (P Q : G) (s t u : ℤ) : ℤ := normZ (edgeKernel P Q s t u)

def curve (P Q : G) (s t u : ℤ) : Prop :=
  (cornerScale P Q ^ 2 * discriminant P Q s t u - 2*imagMoment P Q s t u ^ 2)^2 =
    cornerScale P Q ^ 2 * realMoment P Q s t u ^ 2 * discriminant P Q s t u

private theorem scale_im (k : ℤ) (z : G) : ((k:G)*z).im=k*z.im := by simp [Zsqrtd.im_mul]
private theorem scale_re (k : ℤ) (z : G) : ((k:G)*z).re=k*z.re := by simp [Zsqrtd.re_mul]

private theorem conjugate_offset (z : G) : offset (star z) = -offset z := by
  rw [offset,←star_pow,Zsqrtd.im_star]
  rfl

theorem light_im (P Q R : G) (s t u : ℤ) :
    (edgeKernel P Q s t u * R^8).im =
      s*offset (lightWord P Q R)+t*offset (lightWord Q P R)-u*offset (lightWord R P Q) := by
  have C : ((star P*star Q)^8 * R^8).im = -offset (lightWord R P Q) := by
    have E : (star P*star Q)^8 * R^8 = star ((lightWord R P Q)^2) := by
      simp only [lightWord,star_pow,star_mul,star_star,←pow_mul,Nat.reduceMul,mul_pow]
      ring
    rw [E,Zsqrtd.im_star]
    rfl
  have A : (star P*Q)^8 * R^8 = (lightWord P Q R)^2 := by
    simp [lightWord,←pow_mul,mul_pow]
  have B : (P*star Q)^8 * R^8 = (lightWord Q P R)^2 := by
    simp [lightWord,←pow_mul,mul_pow,mul_comm]
  unfold edgeKernel
  simp only [add_mul,mul_assoc,Zsqrtd.im_add,scale_im,A,B,C,offset]
  ring

private theorem diff_im (P Q R : G) (s t : ℤ) :
    (difference P Q s t * R^8).im =
      s*offset (lightWord P Q R)-t*offset (lightWord Q P R) := by
  have A : (star P*Q)^8 * R^8 = (lightWord P Q R)^2 := by
    simp [lightWord,←pow_mul,mul_pow]
  have B : (P*star Q)^8 * R^8 = (lightWord Q P R)^2 := by
    simp [lightWord,←pow_mul,mul_pow,mul_comm]
  simp only [difference,sub_mul,mul_assoc,Zsqrtd.im_sub,scale_im,A,B,offset]

private theorem axis_factor {C B : G} (nz : C.re ≠ 0)
    (cop : EFEComposite.Primitive C) : (B*C).im=0 ↔ ∃ k : ℤ, B=(k:G)*star C := by
  constructor
  · intro H
    rw [Zsqrtd.im_mul] at H
    have E : C.re ∣ C.im*B.re := ⟨-B.im,by linear_combination H⟩
    have cop' : Int.gcd C.re C.im=1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_nat_coprime.mpr cop)
    obtain ⟨k,K⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one E cop'
    have I : B.im=k*(-C.im) := by
      apply mul_left_cancel₀ nz
      rw [K] at H
      linear_combination H
    exact ⟨k,by ext <;> simp [K,I,mul_comm]⟩
  · rintro ⟨k,rfl⟩
    rw [mul_assoc,mul_comm (star C) C,←Zsqrtd.norm_eq_mul_conj,←Int.cast_mul]
    simp

private theorem norm_as_prod (z : G) : ((normZ z:ℤ):G)=z*star z := by
  rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]

private theorem heavy_im (P Q R : G) :
    offset (heavyWord P Q R) =
      (normZ P*normZ Q*normZ R)^2 * ((P*Q*R)^4).im := by
  rw [heavyWord,←norm_as_prod,←norm_as_prod,←norm_as_prod,offset]
  have E : (((normZ P:ℤ):G)*((normZ Q:ℤ):G)*((normZ R:ℤ):G)*(P*Q*R)^2)^2 =
      (((normZ P*normZ Q*normZ R)^2:ℤ):G)*(P*Q*R)^4 := by
    push_cast
    ring
  rw [E,scale_im]

private theorem cast_star (k : ℤ) : star ((k:ℤ):G)=(k:G) := by simp

private theorem sq_sign {s : ℤ} (h : Sign s) : s^2=1 := by rcases h with e|e <;> norm_num [e]

private theorem recover_algebra {P Q R : G} {s t u k : ℤ}
    (E : edgeKernel P Q s t u=(k:G)*star (R^8)) :
    let a := cornerScale P Q
    let m := k*(normZ R)^4
    let H := offset (heavyWord P Q R)
    let Y := (difference P Q s t * R^8).im
    discriminant P Q s t u = m^2 ∧
    imagMoment P Q s t u = k*Y ∧
    a^2*m^2-a*realMoment P Q s t u*m = 2*k^2*H^2 := by
  let a := cornerScale P Q
  let B := (P*Q*R)^4
  let m := k*(normZ R)^4
  have Z : star (edgeKernel P Q s t u)=(k:G)*R^8 := by
    rw [E,star_mul,star_star,cast_star,mul_comm]
  have I : imagMoment P Q s t u = k*(difference P Q s t * R^8).im := by
    rw [imagMoment,Z,mul_left_comm,scale_im]
  have M : realMoment P Q s t u=k*(B^2).re := by
    rw [realMoment,Z,mul_left_comm,scale_re]
    congr 2
    unfold B
    ring
  have D : discriminant P Q s t u=m^2 := by
    unfold discriminant m
    rw [E,normZ_mul,normZ_star,normZ_pow]
    simp [normZ,mul_pow,←pow_mul]
  have Bn : normZ B = a*(normZ R)^4 := by
    unfold B a cornerScale
    rw [normZ_pow,normZ_mul,normZ_mul,mul_pow]
  have Bi : a*(normZ R)^4-(B^2).re=2*B.im^2 := by
    rw [←Bn]
    simp [normZ,pow_two,Zsqrtd.re_mul]
    ring
  refine ⟨D,I,?_⟩
  change a^2*m^2-a*realMoment P Q s t u*m=2*k^2*(offset (heavyWord P Q R))^2
  rw [M,heavy_im]
  calc
    _ = k^2*a*(normZ R)^4*(a*(normZ R)^4-(B^2).re) := by unfold m; ring
    _ = _ := by rw [Bi]; unfold a cornerScale B; ring

/-- The selected signed moment is necessary and sufficient for the
heavy equation after exact recovery of the primitive third direction. -/
theorem signed_moment_iff {P Q R : G} {s t u v k : ℤ} (V : Sign v) (kn : k≠0)
    (E : edgeKernel P Q s t u=(k:G)*star (R^8)) :
    (v*offset (heavyWord P Q R)=s*offset (lightWord P Q R)-t*offset (lightWord Q P R)) ↔
      cornerScale P Q * realMoment P Q s t u * (k*(normZ R)^4) =
        cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u ^ 2 ∧
      0≤k*imagMoment P Q s t u*(v*offset (heavyWord P Q R)) := by
  obtain ⟨D,I,J⟩ := recover_algebra E
  let a := cornerScale P Q
  let m := k*(normZ R)^4
  let H := offset (heavyWord P Q R)
  let Y := (difference P Q s t * R^8).im
  change a^2*m^2-a*realMoment P Q s t u*m=2*k^2*H^2 at J
  change imagMoment P Q s t u=k*Y at I
  change discriminant P Q s t u=m^2 at D
  rw [←diff_im P Q R s t]
  change v*H=Y ↔
    a*realMoment P Q s t u*m=a^2*discriminant P Q s t u-2*imagMoment P Q s t u^2 ∧
      0≤k*imagMoment P Q s t u*(v*H)
  rw [D,I]
  have vv : v^2=1 := sq_sign V
  have sq : (v*H)^2=H^2 := by rw [mul_pow,vv,one_mul]
  have kp : 0<k^2 := sq_pos_of_ne_zero kn
  constructor
  · intro h
    constructor
    · have hY : Y^2=H^2 := (congrArg (fun x : ℤ => x^2) h).symm.trans sq
      rw [show (k*Y)^2=k^2*Y^2 by ring,hY]
      linear_combination -J
    · rw [←h]
      nlinarith only [mul_nonneg (sq_nonneg k) (sq_nonneg (v*H))]
  · rintro ⟨h,sgn⟩
    have E0 : 2*k^2*H^2=2*k^2*Y^2 := by linear_combination -J-h
    have e : (v*H)^2=Y^2 := by
      rw [sq]
      exact mul_left_cancel₀ (by positivity : 2*k^2≠0) E0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with same|opp
    · exact same
    · rw [opp] at sgn
      have ny : Y=0 := by
        by_contra neq
        have G := mul_pos kp (sq_pos_of_ne_zero neq)
        nlinarith only [sgn,G]
      simpa [ny] using opp

theorem curve_from_moment {P Q R : G} {s t u k : ℤ}
    (E : edgeKernel P Q s t u=(k:G)*star (R^8))
    (h : cornerScale P Q * realMoment P Q s t u * (k*(normZ R)^4) =
      cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u ^ 2) :
    curve P Q s t u := by
  obtain ⟨D,_,_⟩ := recover_algebra E
  unfold curve
  rw [←h,D]
  ring

private theorem odd_real_eighth {z : G} (h : Odd (normZ z)) : Odd (z^8).re := by
  have sq_odd (w : G) : Odd (normZ w) → Odd (w^2).re := by
    rintro ⟨k,K⟩
    refine ⟨k-w.im^2,?_⟩
    simp [pow_two,Zsqrtd.re_mul,normZ] at K ⊢
    linarith
  have H := sq_odd (z^4) (by rw [normZ_pow]; exact h.pow)
  simpa only [←pow_mul,Nat.reduceMul] using H

private theorem odd_kernel {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {s t u : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) :
    Odd (edgeKernel P Q s t u).re := by
  have oddSign {x : ℤ} (h : Sign x) : Odd x := by rcases h with e|e <;> simp [e,odd_neg]
  have a : Odd ((star P*Q)^8).re := odd_real_eighth (by rw [normZ_mul,normZ_star]; exact po.mul qo)
  have b : Odd ((P*star Q)^8).re := odd_real_eighth (by rw [normZ_mul,normZ_star]; exact po.mul qo)
  have c : Odd ((star P*star Q)^8).re :=
    odd_real_eighth (by rw [normZ_mul,normZ_star,normZ_star]; exact po.mul qo)
  simp only [edgeKernel,Zsqrtd.re_add,scale_re]
  exact (((oddSign S).mul a).add_odd ((oddSign T).mul b)).add_odd ((oddSign U).mul c)

theorem real_moment_ne_zero {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {s t u : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) :
    realMoment P Q s t u≠0 := by
  let A := (P*Q)^8
  let K := edgeKernel P Q s t u
  have Ao : Odd A.re := odd_real_eighth (by rw [normZ_mul]; exact po.mul qo)
  have Ko := odd_kernel po qo S T U
  have Ai : Even A.im := by
    unfold A
    rw [show (8:ℕ)=4*2 by decide,pow_mul,pow_two,Zsqrtd.im_mul]
    exact ⟨((P*Q)^4).re*((P*Q)^4).im,by ring⟩
  have O : Odd (realMoment P Q s t u) := by
    change Odd (A*star K).re
    have H := (Ao.mul Ko).add_even (Ai.mul_right K.im)
    simpa [Zsqrtd.re_mul,Zsqrtd.im_star,Zsqrtd.re_star] using H
  intro hz
  obtain ⟨k,H⟩ := O
  omega

/-- This exact criterion keeps the sign of the recovered norm and the sign
of the heavy projection. The Gaussian blocks may have composite norms. -/
theorem signed_recovery_iff {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (RP : EFEComposite.Primitive R) (Rgt : 1<normZ R)
    {s t u v : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) (V : Sign v) :
    SignedFit P Q R s t u v ↔
      ∃ k : ℤ, k≠0 ∧ edgeKernel P Q s t u=(k:G)*star (R^8) ∧
        cornerScale P Q * realMoment P Q s t u * (k*(normZ R)^4) =
          cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u ^ 2 ∧
        0≤k*imagMoment P Q s t u*(v*offset (heavyWord P Q R)) := by
  have H := axis_factor (EFEComposite.pow_off_axes RP ro Rgt (by decide : 0<8)).1
    (EFEComposite.primitive_pow RP ro 8) (B:=edgeKernel P Q s t u)
  have light : (s*offset (lightWord P Q R)+t*offset (lightWord Q P R)=u*offset (lightWord R P Q)) ↔
        (edgeKernel P Q s t u * R^8).im=0 := by
    rw [light_im,sub_eq_zero]
  constructor
  · intro board
    obtain ⟨k,K⟩ := H.mp (light.mp board.1)
    have kn : k≠0 := by
      intro hk
      have OddK := odd_kernel po qo S T U
      rw [K,hk,Int.cast_zero,zero_mul] at OddK
      simp at OddK
    exact ⟨k,kn,K,(signed_moment_iff V kn K).mp board.2⟩
  · rintro ⟨k,kn,K,h,sgn⟩
    exact ⟨light.mpr (H.mpr ⟨k,K⟩),(signed_moment_iff V kn K).mpr ⟨h,sgn⟩⟩

/-- The two-block equation holds for the actual primitive all-half words. -/
theorem curve_from_signed {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (RP : EFEComposite.Primitive R) (Rgt : 1<normZ R)
    {s t u v : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) (V : Sign v)
    (board : SignedFit P Q R s t u v) : curve P Q s t u := by
  obtain ⟨k,_,K,h,_⟩ := (signed_recovery_iff po qo ro RP Rgt S T U V).mp board
  exact curve_from_moment K h

private theorem fit_sign {n x : ℤ} (h : |n|=|x|) : ∃ s : ℤ, Sign s ∧ x=s*n := by
  rcases abs_eq_abs.mp h with e|e
  · exact ⟨1,Or.inl rfl,by omega⟩
  · exact ⟨-1,Or.inr rfl,by omega⟩

private theorem abs_sign {s x : ℤ} (hs : Sign s) : |s*x|=|x| := by
  rcases hs with e|e <;> simp [e]

/-- At either heavy edge, the two signed equations are equivalent to the
four integer direction fits. Reflection changes the second corner sign. -/
theorem board_fit_iff {P Q R : G} {heavy : Fin 4} (eh : 2≤heavy.val) :
    (∃ a b : ℤ, Fits (lightWord P Q R) a b 0 ∧ Fits (lightWord Q P R) a b 1 ∧
      Fits (lightWord R P Q) a b (otherEdge heavy) ∧ Fits (heavyWord P Q R) a b heavy) ↔
    ∃ (s t u v : ℤ), Sign s ∧ Sign t ∧ Sign u ∧ Sign v ∧ SignedFit P Q R s t u v := by
  let w : ℤ := if heavy=2 then -1 else 1
  let X := offset (lightWord P Q R)
  let Y := offset (lightWord Q P R)
  let Z := offset (lightWord R P Q)
  let H := offset (heavyWord P Q R)
  have sw : Sign w := by unfold w; split <;> simp [Sign]
  have ww : w*w=1 := by simpa only [pow_two] using sq_sign sw
  have E (a b : ℤ) : directions a b (otherEdge heavy)=a+w*b := by
    fin_cases heavy
    · norm_num at eh
    · norm_num at eh
    · simp [directions,otherEdge,w,sub_eq_add_neg]
    · simp [directions,otherEdge,w]
  have F (a b : ℤ) : directions a b heavy=a-w*b := by
    fin_cases heavy
    · norm_num at eh
    · norm_num at eh
    · simp [directions,w]
    · simp [directions,w]
  change (∃ a b : ℤ, |X|=|a| ∧ |Y|=|b| ∧
      |Z|=|directions a b (otherEdge heavy)| ∧ |H|=|directions a b heavy|) ↔ _
  constructor
  · rintro ⟨a,b,hx,hy,hz,hh⟩
    obtain ⟨s,S,xs⟩ := fit_sign hx
    obtain ⟨t,T,yt⟩ := fit_sign hy
    obtain ⟨u,U,zu⟩ := fit_sign hz
    obtain ⟨v,V,hv⟩ := fit_sign hh
    refine ⟨s,w*t,u,v,S,sign_mul sw T,U,V,?_,?_⟩
    · rw [E,xs,yt] at zu
      change s*X+(w*t)*Y=u*Z
      linear_combination zu
    · rw [F,xs,yt] at hv
      change v*H=s*X-(w*t)*Y
      linear_combination -hv
  · rintro ⟨s,t,u,v,S,T,U,V,light,heavyEq⟩
    change s*X+t*Y=u*Z at light
    change v*H=s*X-t*Y at heavyEq
    refine ⟨s*X,w*(t*Y),(abs_sign S).symm,?_,?_,?_⟩
    · rw [abs_sign sw,abs_sign T]
    · rw [E,←mul_assoc,ww,one_mul,light,abs_sign U]
    · rw [F,←mul_assoc,ww,one_mul,←heavyEq,abs_sign V]

#print axioms board_fit_iff

#print axioms signed_recovery_iff
#print axioms curve_from_signed
#print axioms real_moment_ne_zero

#print axioms signed_moment_iff
#print axioms curve_from_moment
end MagicSquareCenter.TripleLightAllHalfEdge

