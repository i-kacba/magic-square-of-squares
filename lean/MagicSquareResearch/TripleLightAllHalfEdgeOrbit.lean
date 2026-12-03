import MagicSquareResearch.TripleLightAllHalfEdgeCurve
import MagicSquareResearch.EFECoordinateAlgebra

/-! The two sign charts have one common factorization. The equal-sign
orbit with positive relative light sign is excluded at every height. -/
namespace MagicSquareCenter.TripleLightAllHalfEdge

open ThreePrimeResidual
open MagicSquareCenter.TripleLightSixAllHalf (lightWord heavyWord edgeKernel)
open ThreePrimeResidual.SharedEdge.Balanced (Sign)

def deltaForm (a x y : ℤ) : ℤ := a^2+4*y^2+4*x*y

def momentForm (a x y : ℤ) : ℤ := 2*x^2-a^2+2*x*y

def plane (a x y : ℤ) : Prop :=
  (a^2*deltaForm a x y-8*(a^2-y^2)*(x+2*y)^2)^2 =
    a^2*momentForm a x y^2*deltaForm a x y

def cubic (a x y : ℤ) : ℤ := a^2*x-4*y^3+3*a^2*y

def quintic {R : Type*} [CommRing R] (a x y : R) : R :=
  4*x^4*y+32*x^3*y^2-15*x^3*a^2+96*x^2*y^3-69*x^2*y*a^2+
  128*x*y^4-112*x*y^2*a^2+3*x*a^4+64*y^5-64*y^3*a^2+5*y*a^4

theorem plane_components (a x y : ℤ) :
    plane a x y ↔ cubic a x y=0 ∨ quintic a x y=0 := by
  have E :
    (a^2*deltaForm a x y-8*(a^2-y^2)*(x+2*y)^2)^2 -
        a^2*momentForm a x y^2*deltaForm a x y =
      (-4)*cubic a x y*quintic a x y := by
    unfold deltaForm momentForm cubic quintic
    ring
  unfold plane
  rw [←sub_eq_zero,E,mul_eq_zero,mul_eq_zero]
  norm_num

private theorem powers (P Q : G) :
    let A := (P*Q)^8
    let B := (star P*Q)^8
    let a := cornerScale P Q
    normZ A=a^2 ∧ normZ B=a^2 ∧ (P*star Q)^8=star B ∧
      (star P*star Q)^8=star A := by
  dsimp only
  constructor
  · simp [cornerScale,normZ_pow,normZ_mul,←pow_mul]
  constructor
  · simp [cornerScale,normZ_pow,normZ_mul,normZ_star,←pow_mul]
  constructor
  · simp [star_pow,star_mul,mul_comm]
  · simp [star_pow,star_mul,mul_comm]

private theorem scale_im (k : ℤ) (z : G) : ((k:G)*z).im=k*z.im := by simp [Zsqrtd.im_mul]
private theorem scale_re (k : ℤ) (z : G) : ((k:G)*z).re=k*z.re := by simp [Zsqrtd.re_mul]
private theorem sign_sq {s : ℤ} (S : Sign s) : s^2=1 := by rcases S with e|e <;> norm_num [e]

/-- Equal corner signs, after making the other edge sign positive. -/
theorem equal_plane {P Q : G} {s : ℤ} (S : Sign s) :
    curve P Q s s 1 ↔
      plane (cornerScale P Q) ((P*Q)^8).re (s*((star P*Q)^8).re) := by
  let A := (P*Q)^8
  let B := (star P*Q)^8
  let a := cornerScale P Q
  let x := A.re
  let y := s*B.re
  let K := edgeKernel P Q s s 1
  let D := difference P Q s s
  obtain ⟨NA,NB,F,G'⟩ := powers P Q
  change normZ A=a^2 at NA
  change normZ B=a^2 at NB
  have kr : K.re=x+2*y := by
    simp only [K,edgeKernel,F,G',Zsqrtd.re_add,scale_re,Zsqrtd.re_star,x,y,Int.cast_one,one_mul]
    ring
  have ki : K.im=-A.im := by
    simp only [K,edgeKernel,F,G',Zsqrtd.im_add,scale_im,Zsqrtd.im_star,Int.cast_one,one_mul]
    ring
  have dr : D.re=0 := by
    simp only [D,difference,F,Zsqrtd.re_sub,scale_re,Zsqrtd.re_star,sub_self]
  have di : D.im=2*s*B.im := by
    simp only [D,difference,F,Zsqrtd.im_sub,scale_im,Zsqrtd.im_star]
    ring
  have dn : discriminant P Q s s 1=deltaForm a x y := by
    change K.re^2+K.im^2=_
    rw [kr,ki]
    unfold deltaForm x
    unfold normZ at NA
    linear_combination NA
  have mn : realMoment P Q s s 1=momentForm a x y := by
    change (A*star K).re=_
    simp only [Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,kr,ki]
    unfold momentForm x
    unfold normZ at NA
    linear_combination -NA
  have yn : B.im^2=a^2-y^2 := by
    unfold y
    rw [mul_pow,sign_sq S,one_mul]
    unfold normZ at NB
    linarith
  have ineq : imagMoment P Q s s 1^2=4*(a^2-y^2)*(x+2*y)^2 := by
    change ((D*star K).im)^2=_
    simp only [Zsqrtd.im_mul,Zsqrtd.im_star,Zsqrtd.re_star,dr,di,kr,zero_mul,zero_add,mul_pow,sign_sq S,yn]
    ring
  unfold curve plane
  rw [dn,mn,ineq,show 2*(4*(a^2-y^2)*(x+2*y)^2)=8*(a^2-y^2)*(x+2*y)^2 by ring]

/-- Opposite corner signs, after making the other edge sign positive. -/
theorem opposite_plane {P Q : G} {s : ℤ} (S : Sign s) :
    curve P Q s (-s) 1 ↔
      plane (cornerScale P Q) ((P*Q)^8).im (-s*((star P*Q)^8).im) := by
  let A := (P*Q)^8
  let B := (star P*Q)^8
  let a := cornerScale P Q
  let x := A.im
  let y := -s*B.im
  let K := edgeKernel P Q s (-s) 1
  let D := difference P Q s (-s)
  obtain ⟨NA,NB,F,G'⟩ := powers P Q
  change normZ A=a^2 at NA
  change normZ B=a^2 at NB
  have kr : K.re=A.re := by
    simp only [K,edgeKernel,F,G',Zsqrtd.re_add,scale_re,Zsqrtd.re_star,Int.cast_one,Int.cast_neg,one_mul,neg_mul,Zsqrtd.re_neg]
    ring
  have ki : K.im=-(x+2*y) := by
    simp only [K,edgeKernel,F,G',Zsqrtd.im_add,scale_im,Zsqrtd.im_star,x,y,Int.cast_one,Int.cast_neg,one_mul,neg_mul,Zsqrtd.im_neg]
    ring
  have dr : D.re=2*s*B.re := by
    simp only [D,difference,F,Zsqrtd.re_sub,scale_re,Zsqrtd.re_star,Int.cast_neg,neg_mul,Zsqrtd.re_neg]
    ring
  have di : D.im=0 := by
    simp only [D,difference,F,Zsqrtd.im_sub,scale_im,Zsqrtd.im_star,Int.cast_neg,neg_mul,Zsqrtd.im_neg]
    ring
  have dn : discriminant P Q s (-s) 1=deltaForm a x y := by
    change K.re^2+K.im^2=_
    rw [kr,ki]
    unfold deltaForm x
    unfold normZ at NA
    linear_combination NA
  have mn : realMoment P Q s (-s) 1= -(momentForm a x y) := by
    change (A*star K).re=_
    simp only [Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,kr,ki]
    unfold momentForm x
    unfold normZ at NA
    linear_combination NA
  have yn : B.re^2=a^2-y^2 := by
    unfold y
    rw [mul_pow,neg_sq,sign_sq S,one_mul]
    unfold normZ at NB
    linarith
  have ineq : imagMoment P Q s (-s) 1^2=4*(a^2-y^2)*(x+2*y)^2 := by
    change ((D*star K).im)^2=_
    have I : (D*star K).im=(2*s*B.re)*(x+2*y) := by
      simp only [Zsqrtd.im_mul,Zsqrtd.im_star,Zsqrtd.re_star,dr,di,ki,zero_mul,add_zero,neg_neg]
    simp only [I,mul_pow,sign_sq S,mul_one,yn]
    ring
  unfold curve plane
  rw [dn,mn,ineq,neg_sq,show 2*(4*(a^2-y^2)*(x+2*y)^2)=8*(a^2-y^2)*(x+2*y)^2 by ring]

private theorem coord_free {p : ℕ} (hp : p.Prime) {z : G} (P : EFEComposite.Primitive z)
    (dp : (p:ℤ) ∣ normZ z) : ¬(p:ℤ)∣z.re ∧ ¬(p:ℤ)∣z.im := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have not_both (hr : (p:ℤ)∣z.re) (hi : (p:ℤ)∣z.im) : False := by
    have H : p ∣ Int.gcd z.re z.im := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
    exact hp.not_dvd_one (P.gcd_eq_one ▸ H)
  unfold normZ at dp
  constructor
  · intro hx
    have E := dvd_sub dp (hx.trans (dvd_pow_self _ (by decide : 2≠0)))
    rw [show z.re^2+z.im^2-z.re^2=z.im^2 by ring] at E
    exact not_both hx (prime.dvd_of_dvd_pow E)
  · intro hy
    have E := dvd_sub dp (hy.trans (dvd_pow_self _ (by decide : 2≠0)))
    rw [show z.re^2+z.im^2-z.im^2=z.re^2 by ring] at E
    exact not_both (prime.dvd_of_dvd_pow E) hy

private theorem no_cubic {p : ℕ} (hp : p.Prime) (p2 : p≠2) {a x y : ℤ}
    (da : (p:ℤ)∣a) (dy : ¬(p:ℤ)∣y) : cubic a x y≠0 := by
  intro H
  have prime := Nat.prime_iff_prime_int.mp hp
  have four : ¬(p:ℤ)∣4 := by
    intro hd
    have E := prime.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by simpa using hd)
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast E))
  have J : 4*y^3=a^2*x+3*a^2*y := by unfold cubic at H; linarith only [H]
  have a2 : (p:ℤ)∣a^2 := da.trans (dvd_pow_self _ (by decide : 2≠0))
  have D : (p:ℤ)∣4*y^3 := by
    rw [J]
    exact dvd_add (dvd_mul_of_dvd_left a2 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a2 _) _)
  exact dy (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp D).resolve_left four))

private theorem fourth_mod16 (n : ℤ) (odd : Odd n) : n^4 ≡ 1 [ZMOD 16] := by
  obtain ⟨k,K⟩ := odd
  have D : (2:ℤ)∣k*(k+1) := by
    by_cases h : (2:ℤ)∣k
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : (2:ℤ)∣k+1) _
  obtain ⟨j,J⟩ := D
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(k^4+2*k^3+k^2+j),?_⟩
  rw [K]
  linear_combination -8*J

private theorem real_eighth_mod16 (z : G) :
    (z^8).re ≡ (normZ z)^4 [ZMOD 16] := by
  have H : (z^8).re=(normZ z)^4-2*(z^4).im^2 := by
    rw [show z^8=z^4*z^4 by ring,Zsqrtd.re_mul,←normZ_pow]
    unfold normZ
    ring
  apply Int.modEq_iff_dvd.mpr
  refine ⟨2*(z.re*z.im*(z.re^2-z.im^2))^2,?_⟩
  rw [H,(EFECoordinateAlgebra.fourth_coords z).2]
  ring

private theorem no_quintic_mod16 {a x y : ℤ}
    (A : a ≡ 1 [ZMOD 16]) (X : x ≡ 1 [ZMOD 16]) (Y : y ≡ 1 [ZMOD 16]) :
    quintic a x y≠0 := by
  have C {z : ℤ} (H : z ≡ 1 [ZMOD 16]) : (z:ZMod 16)=1 := by
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd (1-z) 16).mpr (Int.modEq_iff_dvd.mp H)
    push_cast at E
    linear_combination -E
  intro eq
  have H := congrArg (fun n : ℤ => (n:ZMod 16)) eq
  have E : quintic (1:ZMod 16) 1 1=0 := by
    unfold quintic at H ⊢
    push_cast at H
    simpa only [C A,C X,C Y] using H
  exact (by decide +kernel : quintic (1:ZMod 16) 1 1≠0) E

private theorem support_prime {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q) (Pgt : 1<normZ P)
    (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ (p:ℤ)∣cornerScale P Q ∧
      ¬(p:ℤ)∣((star P*Q)^8).re ∧ ¬(p:ℤ)∣((star P*Q)^8).im := by
  have H : ((normZ P).natAbs:ℤ)=normZ P := by
    rw [Int.natCast_natAbs,abs_of_pos (by omega)]
  have ng : (normZ P).natAbs≠1 := by omega
  obtain ⟨p,hp,D⟩ := Nat.exists_prime_and_dvd ng
  have dp : (p:ℤ)∣normZ P := by rw [←H]; exact_mod_cast D
  have p2 : p≠2 := by
    intro E
    rw [E] at dp
    obtain ⟨k,K⟩ := dp
    obtain ⟨j,J⟩ := po
    omega
  have PS : EFEComposite.Primitive (star P) := by
    simpa only [EFEComposite.Primitive,Zsqrtd.re_star,Zsqrtd.im_star,Int.natAbs_neg] using PP
  have PQ : EFEComposite.Primitive (star P*Q) :=
    EFEComposite.primitive_mul PS QP (by simpa only [normZ_star] using cop)
  have odd : Odd (normZ (star P*Q)) := by rw [normZ_mul,normZ_star]; exact po.mul qo
  have dn : (p:ℤ)∣normZ ((star P*Q)^8) := by
    rw [normZ_pow,normZ_mul,normZ_star]
    exact (dvd_mul_of_dvd_left dp _).trans (dvd_pow_self _ (by decide : 8≠0))
  exact ⟨p,hp,p2,(dvd_mul_of_dvd_left dp _).trans (dvd_pow_self _ (by decide : 4≠0)),
    coord_free hp (EFEComposite.primitive_pow PQ odd 8) dn⟩

/-- The cubic component is excluded in both sign charts using any prime
of the first primitive block. -/
theorem cubic_components_excluded {P Q : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q)
    (Pgt : 1<normZ P) (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs)
    {s : ℤ} (S : Sign s) :
    cubic (cornerScale P Q) ((P*Q)^8).re (s*((star P*Q)^8).re)≠0 ∧
    cubic (cornerScale P Q) ((P*Q)^8).im (-s*((star P*Q)^8).im)≠0 := by
  obtain ⟨p,hp,p2,da,dy,di⟩ := support_prime po qo PP QP Pgt cop
  rcases S with e|e
  · rw [e]
    exact ⟨no_cubic hp p2 da (by simpa using dy),no_cubic hp p2 da (by simpa using di)⟩
  · rw [e]
    exact ⟨no_cubic hp p2 da (by simpa using dy),no_cubic hp p2 da (by simpa using di)⟩

private theorem all_positive_excluded {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q) (RP : EFEComposite.Primitive R)
    (Pgt : 1<normZ P) (Rgt : 1<normZ R) (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs)
    {v : ℤ} (V : Sign v) :
    ¬SignedFit P Q R 1 1 1 v := by
  intro board
  have S : Sign (1:ℤ) := Or.inl rfl
  have E := (equal_plane S).mp (curve_from_signed po qo ro RP Rgt S S S V board)
  simp only [one_mul] at E
  obtain cc | qq := (plane_components _ _ _).mp E
  · have H := (cubic_components_excluded po qo PP QP Pgt cop S).1
    exact H (by simpa only [one_mul] using cc)
  · have L := fourth_mod16 _ (po.mul qo)
    have X := (real_eighth_mod16 (P*Q)).trans (by simpa only [normZ_mul] using L)
    have Y := (real_eighth_mod16 (star P*Q)).trans (by simpa only [normZ_mul,normZ_star] using L)
    exact no_quintic_mod16 L X Y qq

/-- The orbit s=t=u, with either heavy sign, is excluded at all heights.
The proof uses the full primitive composite blocks and no primality of
their norms. -/
theorem same_sign_orbit_excluded {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q) (RP : EFEComposite.Primitive R)
    (Pgt : 1<normZ P) (Rgt : 1<normZ R) (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs)
    {s v : ℤ} (S : Sign s) (V : Sign v) :
    ¬SignedFit P Q R s s s v := by
  rcases S with e|e
  · rw [e]
    exact all_positive_excluded po qo ro PP QP RP Pgt Rgt cop V
  · rw [e]
    intro board
    have V' : Sign (-v) := by rcases V with h|h <;> norm_num [Sign,h]
    apply all_positive_excluded po qo ro PP QP RP Pgt Rgt cop V'
    constructor
    · have h := board.1
      change _+_=_ at h
      change 1*offset (lightWord P Q R)+1*offset (lightWord Q P R)=1*offset (lightWord R P Q)
      linear_combination -h
    · have h := board.2
      change _=_-_ at h
      change (-v)*offset (heavyWord P Q R)=1*offset (lightWord P Q R)-1*offset (lightWord Q P R)
      linear_combination -h

/-- Simultaneous reversal retains the signed fit and normalizes u to one. -/
theorem signed_fit_neg {P Q R : G} {s t u v : ℤ} :
    SignedFit P Q R (-s) (-t) (-u) (-v) ↔ SignedFit P Q R s t u v := by
  constructor
  · rintro ⟨L,H⟩
    constructor
    · linear_combination -L
    · linear_combination -H
  · rintro ⟨L,H⟩
    constructor
    · linear_combination -L
    · linear_combination -H

/-- After normalizing the other edge sign, the remaining sign cases must
lie on their respective quintic charts. This keeps the original sign pairing. -/
theorem remaining_charts {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (PP : EFEComposite.Primitive P) (QP : EFEComposite.Primitive Q) (RP : EFEComposite.Primitive R)
    (Pgt : 1<normZ P) (Rgt : 1<normZ R) (cop : (normZ P).natAbs.Coprime (normZ Q).natAbs)
    {s t v : ℤ} (S : Sign s) (T : Sign t) (V : Sign v) (board : SignedFit P Q R s t 1 v) :
    (s= -1 ∧ t= -1 ∧ quintic (cornerScale P Q) ((P*Q)^8).re (-((star P*Q)^8).re)=0) ∨
    (t= -s ∧ quintic (cornerScale P Q) ((P*Q)^8).im (-s*((star P*Q)^8).im)=0) := by
  have one : Sign (1:ℤ) := Or.inl rfl
  have E := curve_from_signed po qo ro RP Rgt S T one V board
  have NC := cubic_components_excluded po qo PP QP Pgt cop S
  by_cases same : t=s
  · subst t
    have sn : s= -1 := by
      rcases S with p|n
      · have ns := same_sign_orbit_excluded po qo ro PP QP RP Pgt Rgt cop one V
        exact (ns (by simpa only [p] using board)).elim
      · exact n
    have q := ((plane_components _ _ _).mp ((equal_plane S).mp E)).resolve_left NC.1
    exact Or.inl ⟨sn,sn,by simpa only [sn,neg_one_mul] using q⟩
  · have opposite : t= -s := by
      rcases S with p|p <;> rcases T with q|q <;> rw [p,q] at same ⊢ <;> omega
    rw [opposite] at E
    exact Or.inr ⟨opposite,((plane_components _ _ _).mp ((opposite_plane S).mp E)).resolve_left NC.2⟩

theorem dyadic_chart_values :
    quintic (1:ℤ) 1 1=72 ∧ quintic (1:ℤ) 1 (-1)=0 ∧ quintic (1:ℤ) 0 0=0 := by
  decide +kernel

/-- Exchanging the corner tags exchanges their signs and reverses the
heavy factor. This identifies the two opposite-corner charts. -/
theorem signed_fit_swap {P Q R : G} {s t u v : ℤ} :
    SignedFit Q P R t s u (-v) ↔ SignedFit P Q R s t u v := by
  unfold SignedFit
  rw [MagicSquareCenter.TripleLightSixAllHalf.lightWord_swap R Q P,
    ←MagicSquareCenter.TripleLightSixAllHalf.heavyWord_swap₁ P Q R]
  constructor
  · rintro ⟨L,H⟩
    exact ⟨by linear_combination L,by linear_combination -H⟩
  · rintro ⟨L,H⟩
    exact ⟨by linear_combination L,by linear_combination -H⟩

#print axioms signed_fit_swap

#print axioms signed_fit_neg
#print axioms remaining_charts
#print axioms dyadic_chart_values

#print axioms plane_components
#print axioms equal_plane
#print axioms opposite_plane
#print axioms cubic_components_excluded
#print axioms same_sign_orbit_excluded
end MagicSquareCenter.TripleLightAllHalfEdge

