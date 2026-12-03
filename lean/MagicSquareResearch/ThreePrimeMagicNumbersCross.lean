import MagicSquareResearch.ThreePrimeMagicNumbersLike
import MagicSquareResearch.ThreePrimeMagicNumbersCrossArith
import MagicSquareResearch.ResidueBranches

/-! The two crossed pairings for the distinguished prime-square denominator. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit MagicSquareCenter EFEExceptional

def crossName (eff : Bool) : Paired := if eff then .effCross else .cffCross

private theorem signs {x : ℚ} (h : x^2=1) : x=1 ∨ x= -1 := by
  have H : (x-1)*(x+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp H with H|H
  · left
    linarith only [H]
  · right
    linarith only [H]

private theorem half_coordinates {p : ℕ} (hp : p.Prime) (po : p%2=1) {a : G} (na : normZ a=p) :
    ∃ x y : ℚ, x≠0 ∧ y≠0 ∧ x^2+y^2=1 ∧ meanW p a=x^2-y^2 := by
  obtain ⟨P⟩ := component hp po na
  have axes : (a^2).re≠0 ∧ (a^2).im≠0 := by
    simpa only [pow_one,mul_one] using AuditStageOne.axes_of_factor hp (w:=1) P 1 (by decide) (by simp)
  obtain ⟨RX,IY⟩ := axes
  have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have N : (a^2).re^2+(a^2).im^2=(p:ℤ)^2 := by
    change normZ (a^2)=(p:ℤ)^2
    rw [normZ_pow,na]
  have C : (a^4).re=(a^2).re^2-(a^2).im^2 := by
    rw [show 4=2*2 by decide,pow_mul,pow_two,Zsqrtd.re_mul]
    ring
  refine ⟨((a^2).re:ℚ)/p,((a^2).im:ℚ)/p,div_ne_zero (by exact_mod_cast RX) p0,
    div_ne_zero (by exact_mod_cast IY) p0,?_ ,?_⟩
  · rw [div_pow,div_pow,←add_div]
    exact (div_eq_iff (pow_ne_zero _ p0)).mpr (by rw [one_mul]; exact_mod_cast N)
  · rw [meanW,div_pow,div_pow,←sub_div]
    congr 1
    exact_mod_cast C

private theorem half_cubed {w x y : ℚ} (N : x^2+y^2=1) (W : w=x^2-y^2) :
    1+cheb3 w=2*(x*(2*w-1))^2 ∧ 1-cheb3 w=2*(y*(2*w+1))^2 := by
  have H : 1+w=2*x^2 := by linear_combination W-N
  have J : 1-w=2*y^2 := by linear_combination -N-W
  constructor
  · unfold cheb3
    linear_combination (2*w-1)^2*H
  · unfold cheb3
    linear_combination (2*w+1)^2*J

private theorem half_fourth {w x y : ℚ} (N : x^2+y^2=1) (W : w=x^2-y^2) :
    1+cheb4 w=2*(2*w^2-1)^2 ∧ 1-cheb4 w=2*(4*w*x*y)^2 := by
  constructor
  · unfold cheb4
    ring
  · have H : 1-w^2=(2*x*y)^2 := by
      linear_combination -(1+x^2+y^2)*N-(w+x^2-y^2)*W
    unfold cheb4
    linear_combination 8*w^2*H

private theorem plus_nonzero {z s v : ℚ} (h : s^2=1) (v0 : v≠0) (hv : v^2=1-z^2) :
    1+s*z≠0 := by
  intro H
  have C : 1-z^2=0 := by linear_combination (1-s*z)*H+z^2*h
  exact pow_ne_zero _ v0 (hv.trans C)

private theorem signed_half {z s v : ℚ} (hs : s^2=1)
    (hp : ∃ t : ℚ, 1+z=2*t^2) (hm : ∃ t : ℚ, 1-z=2*t^2)
    (v0 : v≠0) (hv : v^2=1-z^2) : ∃ t : ℚ, t≠0 ∧ 1+s*z=2*t^2 := by
  obtain ⟨t,ht⟩ : ∃ t : ℚ, 1+s*z=2*t^2 := by
    rcases signs hs with h|h
    · simpa only [h,one_mul] using hp
    · simpa only [h,neg_one_mul,sub_eq_add_neg] using hm
  refine ⟨t,?_,ht⟩
  intro H
  apply plus_nonzero hs v0 hv
  rw [ht,H]
  norm_num

private theorem sq_div {t k f : ℚ} (k0 : k≠0) (h : t^2=k^2*f) :
    ∃ z : ℚ, z^2=f := by
  refine ⟨t/k,?_⟩
  rw [div_pow,h,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ k0)]

private theorem extract_cross {w x y s3 s4 i j : ℚ}
    (w0 : w≠0) (x0 : x≠0) (y0 : y≠0) (N : x^2+y^2=1) (W : w=x^2-y^2)
    (s30 : s3≠0) (s40 : s4≠0) (hs3 : s3^2=1-(cheb3 w)^2) (hs4 : s4^2=1-(cheb4 w)^2)
    (hi : i^2=1) (hj : j^2=1)
    (H : ∃ t : ℚ, t^2=bracket (i*cheb3 w) (j*cheb4 w)) :
    ∃ w' : ℚ, (w'=w ∨ w'= -w) ∧
      ((∃ z : ℚ, z^2=cross6 w') ∨ (∃ z : ℚ, z^2=cross8 w')) := by
  have aux {w x y s3 s4 : ℚ} (w0 : w≠0) (x0 : x≠0) (y0 : y≠0)
      (N : x^2+y^2=1) (W : w=x^2-y^2) (s30 : s3≠0) (s40 : s4≠0)
      (hs3 : s3^2=1-(cheb3 w)^2) (hs4 : s4^2=1-(cheb4 w)^2)
      (H : ∃ t : ℚ, t^2=bracket (cheb3 w) (j*cheb4 w)) :
      (∃ z : ℚ, z^2=cross6 w) ∨ (∃ z : ℚ, z^2=cross8 w) := by
    obtain ⟨t,ht⟩ := H
    have H3 := (half_cubed N W).2
    have Y : y*(2*w+1)≠0 := by
      intro h
      apply plus_nonzero (s:= -1) (by norm_num) s30 hs3
      rw [neg_one_mul,←sub_eq_add_neg,H3,h]
      norm_num
    rcases signs hj with h|h
    · right
      rw [h,one_mul,crossed_octic_factor,H3] at ht
      have K : 1-w^2=(2*x*y)^2 := by
        linear_combination -(1+x^2+y^2)*N-(w+x^2-y^2)*W
      rw [K] at ht
      refine sq_div (t:=t) (k:=4*w*(2*x*y)*(y*(2*w+1))) ?_ ?_
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w0)
          (mul_ne_zero (mul_ne_zero (by norm_num) x0) y0)) Y
      · linear_combination ht
    · left
      rw [h,neg_one_mul,crossed_sextic_factor,H3] at ht
      have non : 1-2*w^2≠0 := by
        intro hn
        apply plus_nonzero (s:=1) (by norm_num) s40 hs4
        rw [one_mul,(half_fourth N W).1]
        have zn : 2*w^2-1=0 := by linear_combination -hn
        rw [zn]
        norm_num
      refine sq_div (t:=t) (k:=2*w*(1-2*w^2)*(y*(2*w+1))) ?_ ?_
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w0) non) Y
      · linear_combination ht
  rcases signs hi with h|h
  · exact ⟨w,Or.inl rfl,aux w0 x0 y0 N W s30 s40 hs3 hs4 (by simpa only [h,one_mul] using H)⟩
  · refine ⟨-w,Or.inr rfl,aux (neg_ne_zero.mpr w0) y0 x0 ?_ ?_ s30 s40 ?_ ?_ ?_⟩
    · linarith only [N]
    · linarith only [W]
    · rw [cheb3_neg,neg_sq]
      exact hs3
    · rw [cheb4_neg]
      exact hs4
    · simpa only [h,neg_one_mul,cheb3_neg,cheb4_neg] using H

private theorem cross_signed_conics {u v c d x y : ℚ} (u0 : u≠0)
    (o : Orientation) (h : Signed o u v c d)
    (left : u^2+d^2+2*x*u*d=1-x^2)
    (right : v^2+c^2+2*y*v*c=1-y^2)
    {s : ℚ} (s0 : s≠0) (hs : s^2=(1+(o.eta:ℚ)*x)*(1+((o.eps:ℚ)*(o.delta:ℚ))*y)) :
    ∃ z : ℚ, z^2=bracket ((o.eta:ℚ)*x) (((o.eps:ℚ)*(o.delta:ℚ))*y) := by
  obtain ⟨h0,h1⟩ := h
  have es := sign_sq (R:=ℚ) o.eps o.eps_sq
  have ts := sign_sq (R:=ℚ) o.eta o.eta_sq
  have ds := sign_sq (R:=ℚ) o.delta o.delta_sq
  rw [h1] at left
  rw [h0] at right
  apply crossed_bracket_square (v:=v) u0 s0 ds hs
  · linear_combination left + (x^2-(u-(o.delta:ℚ)*v)^2)*ts-v^2*ds
  · linear_combination right + (y^2*(o.delta:ℚ)^2-(u+(o.delta:ℚ)*v)^2)*es
      +(y^2-v^2+2*(o.eps:ℚ)*y*u*v)*ds

private theorem fourth_re_at_five {a : G} (na : normZ a=5) : (a^4).re= -7 := by
  have N : a.re^2+a.im^2=5 := na
  have R : -2≤a.re ∧ a.re≤2 := by
    have B : a.re^2≤5 := by nlinarith only [N,sq_nonneg a.im]
    constructor <;> by_contra! h
    · have h' : (3:ℤ)≤ -a.re := by omega
      nlinarith only [B,mul_self_le_mul_self (show (0:ℤ)≤3 by decide) h']
    · have h' : (3:ℤ)≤a.re := by omega
      nlinarith only [B,mul_self_le_mul_self (show (0:ℤ)≤3 by decide) h']
  have I : -2≤a.im ∧ a.im≤2 := by
    have B : a.im^2≤5 := by nlinarith only [N,sq_nonneg a.re]
    constructor <;> by_contra! h
    · have h' : (3:ℤ)≤ -a.im := by omega
      nlinarith only [B,mul_self_le_mul_self (show (0:ℤ)≤3 by decide) h']
    · have h' : (3:ℤ)≤a.im := by omega
      nlinarith only [B,mul_self_le_mul_self (show (0:ℤ)≤3 by decide) h']
  have E : (a^4).re=a.re^4-6*a.re^2*a.im^2+a.im^4 := by
    simp only [pow_succ,pow_zero,one_mul,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  rw [E]
  obtain ⟨rlo,rhi⟩ := R
  obtain ⟨ilo,ihi⟩ := I
  interval_cases a.re <;> interval_cases a.im <;> norm_num at N <;> norm_num

/-- Both crossed rows fail using the same denominator obstruction as
the like pairings, with a four-value integer certificate at p=5. -/
theorem primitive_grid_avoids_cross (eff : Bool) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pm : p%4=1)
    {x y : ℤ} (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Physical.Fits (namedWord (crossName eff).name a b c) x y := by
  intro fit
  let m := crossName eff
  let w := namedWord m.name a b c
  let z := fun j => direction e (w j)
  let d := fun j => rationalOffset e (w j)
  let W := (a^4).re
  let ww := meanW p a
  let x' := if eff then cheb4 ww else cheb3 ww
  let y' := if eff then cheb3 ww else cheb4 ww
  have po : p%2=1 := by omega
  have ep : e≠0 := by rw [he]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero) hr.ne_zero
  have magni := (paired_hypotheses_of_grid m he ep na nb nc distinct fit)
  have di (j : Fin 4) : (z j).im=(d j:ℝ) := (rationalOffset_eq e (w j)).symm
  have dn (j : Fin 4) : d j≠0 := by
    intro h
    exact magni.2.1 j (by rw [di,h,Rat.cast_zero])
  obtain ⟨L,R⟩ := paired_products_in_mean m he hp.ne_zero hq.ne_zero hr.ne_zero na nb nc
  obtain ⟨P,Q⟩ := mean_power_re hp.ne_zero na
  obtain ⟨⟨s3,s30,hs3⟩,⟨s4,s40,hs4⟩⟩ := mean_sines hp po na
  have xa : (z 0*z 3).re=(x':ℝ) := by
    cases eff
    · have l : z 0*z 3=(mean a)^6 := L
      rw [l]
      exact P
    · have r : z 0*z 3=(mean a)^8 := R
      rw [r]
      exact Q
  have ya : (z 1*z 2).re=(y':ℝ) := by
    cases eff
    · have r : z 1*z 2=(mean a)^8 := R
      rw [r]
      exact Q
    · have l : z 2*z 1=(mean a)^6 := L
      rw [mul_comm (z 1) (z 2),l]
      exact P
  obtain ⟨o,oriented⟩ := signed_layout (layout_of_fits fit)
  let i : ℚ := o.eta
  let j : ℚ := (o.eps:ℚ)*(o.delta:ℚ)
  have hi : i^2=1 := sign_sq o.eta o.eta_sq
  have hj : j^2=1 := by dsimp [j]; rw [mul_pow,sign_sq o.eps o.eps_sq,sign_sq o.delta o.delta_sq,one_mul]
  obtain ⟨X,Y,X0,Y0,N,V⟩ := half_coordinates hp po na
  have H3 := half_cubed N V
  have H4 := half_fourth N V
  have half3 {s : ℚ} (hs : s^2=1) : ∃ t : ℚ, t≠0 ∧ 1+s*cheb3 ww=2*t^2 :=
    signed_half hs ⟨_,H3.1⟩ ⟨_,H3.2⟩ s30 hs3
  have half4 {s : ℚ} (hs : s^2=1) : ∃ t : ℚ, t≠0 ∧ 1+s*cheb4 ww=2*t^2 :=
    signed_half hs ⟨_,H4.1⟩ ⟨_,H4.2⟩ s40 hs4
  have halfx : ∃ s : ℚ, s≠0 ∧ 1+i*x'=2*s^2 := by
    cases eff
    · exact half3 hi
    · exact half4 hi
  have halfy : ∃ s : ℚ, s≠0 ∧ 1+j*y'=2*s^2 := by
    cases eff
    · exact half4 hj
    · exact half3 hj
  obtain ⟨sx,sx0,hx⟩ := halfx
  obtain ⟨sy,sy0,hy⟩ := halfy
  have hs : (2*sx*sy)^2=(1+i*x')*(1+j*y') := by rw [hx,hy]; ring
  have square := cross_signed_conics (dn 0) o (signed_rationalOffsets e oriented)
    (conic_rat (magni.1 0) (magni.1 3) (di 0) (di 3) xa)
    (conic_rat (magni.1 1) (magni.1 2) (di 1) (di 2) ya)
    (mul_ne_zero (mul_ne_zero (by norm_num) sx0) sy0) hs
  have free := fourth_re_free hp po na
  have W0 : ww≠0 := by
    have n : W≠0 := fun h => free (by change (p:ℤ)∣W; rw [h]; exact dvd_zero _)
    have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    exact div_ne_zero (by exact_mod_cast n) (pow_ne_zero _ p0)
  have out : ∃ w' : ℚ, (w'=ww ∨ w'= -ww) ∧
      ((∃ t : ℚ, t^2=cross6 w') ∨ (∃ t : ℚ, t^2=cross8 w')) := by
    cases eff
    · exact extract_cross W0 X0 Y0 N V s30 s40 hs3 hs4 hi hj square
    · have sq : ∃ t : ℚ, t^2=bracket (j*cheb3 ww) (i*cheb4 ww) := by
        rw [bracket_comm]
        exact square
      exact extract_cross W0 X0 Y0 N V s30 s40 hs3 hs4 hj hi sq
  have range : 13≤p ∨ p=5 := by
    have := hp.two_le
    have notNine : p≠9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp)
    omega
  have B := fourth_re_bound na
  have five (h : p=5) : W = -7 := by
    have n : normZ a=5 := by rwa [h] at na
    exact fourth_re_at_five n
  obtain ⟨w',h|h,sq⟩ := out
  · rw [h] at sq
    exact sq.elim (cross6_prime_not_square hp range B free (fun H => Or.inl (five H)))
      (cross8_prime_not_square hp range B free (fun H => Or.inl (five H)))
  · rw [h] at sq
    have B' : abs (-W)≤(p:ℤ)^2 := by rw [abs_neg]; exact B
    have F' : ¬ (p:ℤ) ∣ -W := fun d => free (dvd_neg.mp d)
    have five' : p=5 → -W= -7 ∨ -W=7 := fun H => Or.inr (by rw [five H]; norm_num)
    have K : -ww=((-W:ℤ):ℚ)/(p:ℚ)^2 := by dsimp [ww,meanW,W]; ring
    rw [K] at sq
    exact sq.elim (cross6_prime_not_square hp range B' F' five')
      (cross8_prime_not_square hp range B' F' five')

#print axioms primitive_grid_avoids_cross
end ThreePrimeResidual.MagicNumbers

