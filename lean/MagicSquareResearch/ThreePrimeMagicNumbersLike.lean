import MagicSquareResearch.ThreePrimeMagicNumbersPairedGrid
import MagicSquareResearch.ThreePrimeMagicNumbersMean
import MagicSquareResearch.ThreePrimeMagicNumbersPrimeDenom
import MagicSquareResearch.EFEExceptionalPhase

/-! The two like-pair classes, using their prime-square denominator. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit MagicSquareCenter EFEExceptional

noncomputable def rationalOffset (e : ℕ) (w : G) : ℚ := (offset w:ℚ)/(e:ℚ)^2

theorem rationalOffset_eq (e : ℕ) (w : G) :
    (rationalOffset e w:ℝ) = (direction e w).im := by
  rw [direction_im]
  simp [rationalOffset]

theorem signed_rationalOffsets (e : ℕ) {w : Fin 4 → G} {o : Orientation}
    (h : Signed o (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    Signed o (rationalOffset e (w 0)) (rationalOffset e (w 1))
      (rationalOffset e (w 2)) (rationalOffset e (w 3)) := by
  obtain ⟨h0,h1⟩ := h
  have E0 : (offset (w 2):ℚ) = (o.eps:ℚ)*((offset (w 0):ℚ)+(o.delta:ℚ)*(offset (w 1):ℚ)) := by
    exact_mod_cast h0
  have E1 : (offset (w 3):ℚ) = (o.eta:ℚ)*((offset (w 0):ℚ)-(o.delta:ℚ)*(offset (w 1):ℚ)) := by
    exact_mod_cast h1
  constructor <;> simp only [rationalOffset]
  · rw [E0]
    simp only [div_eq_mul_inv]
    ring
  · rw [E1]
    simp only [div_eq_mul_inv]
    ring

theorem conic_rat {z t : ℂ} {a b k : ℚ}
    (nz : CircleSquare z) (nt : CircleSquare t)
    (ai : z.im=a) (bi : t.im=b) (kr : (z*t).re=k) :
    a^2+b^2+2*k*a*b=1-k^2 := by
  have H := unit_pair_conic (circleSquare_norm nz) (circleSquare_norm nt)
  rw [ai,bi,kr] at H
  exact_mod_cast H

private theorem like_signed_conics {u v c d x y s : ℚ} (u0 : u≠0) (v0 : v≠0)
    (s0 : s≠0) (hs : s^2=(1-x^2)*(1-y^2)) (o : Orientation)
    (signed : Signed o u v c d)
    (corners : u^2+v^2+2*x*u*v=1-x^2)
    (edges : c^2+d^2+2*y*c*d=1-y^2) :
    ∃ t : ℚ, t^2=4*x^2-(1-y^2) := by
  obtain ⟨h0,h1⟩ := signed
  have es := sign_sq (R:=ℚ) o.eps o.eps_sq
  have ts := sign_sq (R:=ℚ) o.eta o.eta_sq
  have ds := sign_sq (R:=ℚ) o.delta o.delta_sq
  have k : ((o.eps:ℚ)*(o.eta:ℚ))^2=1 := by rw [mul_pow,es,ts,one_mul]
  have kpm : (o.eps:ℚ)*(o.eta:ℚ)=1 ∨ (o.eps:ℚ)*(o.eta:ℚ)= -1 := by
    have H : ((o.eps:ℚ)*(o.eta:ℚ)-1)*((o.eps:ℚ)*(o.eta:ℚ)+1)=0 := by
      linear_combination k
    rcases mul_eq_zero.mp H with H|H
    · left
      linarith only [H]
    · right
      linarith only [H]
  have halves : (u+(o.delta:ℚ)*v)^2+(u-(o.delta:ℚ)*v)^2=2*(u^2+v^2) := by
    linear_combination 2*v^2*ds
  have cd : c*d = ((o.eps:ℚ)*(o.eta:ℚ))*(u^2-v^2) := by
    rw [h0,h1]
    linear_combination -(o.eps:ℚ)*(o.eta:ℚ)*v^2*ds
  have ed : 2*(u^2+v^2)+2*y*(((o.eps:ℚ)*(o.eta:ℚ))*(u^2-v^2))=1-y^2 := by
    have E : c^2+d^2 = 2*(u^2+v^2) := by
      rw [h0,h1,mul_pow,mul_pow,es,ts,one_mul,one_mul,halves]
    have F : c^2+d^2+2*y*c*d=c^2+d^2+2*y*(c*d) := by ring
    rwa [F,E,cd] at edges
  rcases kpm with hp|hn
  · apply like_quotient_square u0 s0 hs corners
    rw [hp,one_mul] at ed
    linear_combination ed
  · have corners' : v^2+u^2+2*x*v*u=1-x^2 := by linear_combination corners
    apply like_quotient_square v0 s0 hs corners'
    rw [hn] at ed
    linear_combination ed

def likeName (eff : Bool) : Paired := if eff then .effLike else .cffLike

private theorem like_grid_quotient (eff : Bool) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (po : p%2=1)
    {x y : ℤ} (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (fit : Physical.Fits (namedWord (likeName eff).name a b c) x y) :
    let w := meanW p a
    let x := if eff then cheb4 w else cheb3 w
    let y := if eff then cheb3 w else cheb4 w
    ∃ t : ℚ, t^2=4*x^2-(1-y^2) := by
  let m := likeName eff
  let w := namedWord m.name a b c
  let z := fun j => direction e (w j)
  let d := fun j => rationalOffset e (w j)
  let x' := if eff then cheb4 (meanW p a) else cheb3 (meanW p a)
  let y' := if eff then cheb3 (meanW p a) else cheb4 (meanW p a)
  have ep : e≠0 := by rw [he]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero) hr.ne_zero
  have magni := (paired_hypotheses_of_grid m he ep na nb nc distinct fit)
  have di (j : Fin 4) : (z j).im=(d j:ℝ) := (rationalOffset_eq e (w j)).symm
  have dn (j : Fin 4) : d j≠0 := by
    intro h
    exact magni.2.1 j (by rw [di,h,Rat.cast_zero])
  obtain ⟨L,R⟩ := paired_products_in_mean m he hp.ne_zero hq.ne_zero hr.ne_zero na nb nc
  obtain ⟨P,Q⟩ := mean_power_re hp.ne_zero na
  obtain ⟨⟨s,s0,hs⟩,⟨t,t0,ht⟩⟩ := mean_sines hp po na
  have cRe : (z 0*z 1).re=(x':ℝ) := by
    cases eff
    · have l : z 0*z 1=(mean a)^6 := L
      rw [l]
      exact P
    · have r : z 0*z 1=(mean a)^8 := R
      rw [r]
      exact Q
  have eRe : (z 2*z 3).re=(y':ℝ) := by
    cases eff
    · have r : z 2*z 3=(mean a)^8 := R
      rw [r]
      exact Q
    · have l : z 2*z 3=(mean a)^6 := L
      rw [l]
      exact P
  have cs : (s*t)^2=(1-x'^2)*(1-y'^2) := by
    rw [mul_pow,hs,ht]
    cases eff <;> simp [x',y',mul_comm]
  obtain ⟨o,oriented⟩ := signed_layout (layout_of_fits fit)
  exact like_signed_conics (dn 0) (dn 1) (mul_ne_zero s0 t0) cs o
    (signed_rationalOffsets e oriented)
    (conic_rat (magni.1 0) (magni.1 1) (di 0) (di 1) cRe)
    (conic_rat (magni.1 2) (magni.1 3) (di 2) (di 3) eRe)

/-- Both like-pair rows are excluded without the external curve input. -/
theorem primitive_grid_avoids_like (eff : Bool) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (p5 : 5≤p) (po : p%2=1)
    {x y : ℤ} (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Physical.Fits (namedWord (likeName eff).name a b c) x y := by
  intro fit
  obtain ⟨t,ht⟩ := like_grid_quotient eff he hp hq hr po distinct na nb nc fit
  have B := fourth_re_bound na
  have F := fourth_re_free hp po na
  cases eff
  · change t^2=4*(cheb3 (meanW p a))^2-(1-(cheb4 (meanW p a))^2) at ht
    rw [like_cff_factor] at ht
    have w0 : meanW p a≠0 := by
      have n : (a^4).re≠0 := fun h => F (by rw [h]; exact dvd_zero _)
      have p0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
      exact div_ne_zero (by exact_mod_cast n) (pow_ne_zero _ p0)
    apply cff_like_poly_not_square hp p5 B F
    refine ⟨t/(2*meanW p a),?_⟩
    change (t/(2*meanW p a))^2=cffLikePoly (meanW p a)
    rw [div_pow,ht]
    field_simp [w0]
    ring
  · change t^2=4*(cheb4 (meanW p a))^2-(1-(cheb3 (meanW p a))^2) at ht
    rw [like_eff_factor] at ht
    exact eff_like_poly_not_square hp p5 B F ⟨t,ht⟩

#print axioms primitive_grid_avoids_like
end ThreePrimeResidual.MagicNumbers

