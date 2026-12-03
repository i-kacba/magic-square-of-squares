import MagicSquareResearch.ThreePrimeMagicNumbersPaired
import MagicSquareResearch.ThreePrimeMagicNumbersQuotients
import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Rational circle conics and the exact distinguished-prime denominator. -/
namespace ThreePrimeResidual.MagicNumbers

theorem unit_pair_conic {z t : ℂ} (nz : Complex.normSq z=1) (nt : Complex.normSq t=1) :
    z.im^2+t.im^2+2*(z*t).re*z.im*t.im=1-(z*t).re^2 := by
  have zr : z.re^2=1-z.im^2 := by
    rw [Complex.normSq_apply] at nz
    nlinarith only [nz]
  have tr : t.re^2=1-t.im^2 := by
    rw [Complex.normSq_apply] at nt
    nlinarith only [nt]
  have E : z.im^2+t.im^2+2*(z*t).re*z.im*t.im+(z*t).re^2=
      z.im^2+t.im^2+z.re^2*t.re^2-z.im^2*t.im^2 := by
    rw [Complex.mul_re]
    ring
  rw [zr,tr] at E
  nlinarith only [E]

theorem circleSquare_norm {z : ℂ} (h : CircleSquare z) : Complex.normSq z = 1 := by
  obtain ⟨x,y,n,rfl⟩ := h
  have H : (x:ℝ)^2+(y:ℝ)^2=1 := by exact_mod_cast n
  have E : Complex.normSq ((x:ℂ)+(y:ℂ)*Complex.I)=1 := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith only [H]
  rw [map_pow,E,one_pow]

private theorem gauss_normSq (z : G) : Complex.normSq (gauss z) = (normZ z:ℝ) := by
  simp only [Complex.normSq_apply,gauss_re,gauss_im,normZ]
  push_cast
  ring

theorem fourth_re_free {p : ℕ} (hp : p.Prime) (po : p%2=1) {a : G} (na : normZ a=p) :
    ¬ (p:ℤ) ∣ (a^4).re := by
  obtain ⟨P⟩ := component hp po na
  let : Fact p.Prime := ⟨hp⟩
  let f := (ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)).comp P.f
  have h4 : P.f a^4=0 := by
    rw [show 4=2*2 by decide,pow_mul,P.kill,zero_pow (by decide : 2≠0)]
  have kill : f (a^4)=0 := by
    simp only [map_pow]
    have K := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)) h4
    simpa only [f,RingHom.comp_apply,map_pow,map_zero] using K
  have U : IsUnit (f (star (a^4))) := by
    rw [star_pow,map_pow]
    exact ((P.other).map (ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p))).pow 4
  have E (z : G) : z+star z=(2:G)*(z.re:ℤ) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  intro hd
  have H := congrArg f (E (a^4))
  simp only [map_add,kill,map_mul,map_ofNat,map_intCast,zero_add] at H
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd,mul_zero] at H
  exact U.ne_zero H

theorem fourth_re_bound {p : ℕ} {a : G} (na : normZ a=p) :
    |(a^4).re|≤(p:ℤ)^2 := by
  have H := normZ_pow a 4
  rw [na] at H
  change (a^4).re^2+(a^4).im^2=(p:ℤ)^4 at H
  by_contra! h
  have Q := mul_self_lt_mul_self (sq_nonneg (p:ℤ)) h
  nlinarith only [Q,H,sq_nonneg (a^4).im,sq_abs (a^4).re]

private theorem cube_real (z : ℂ) (h : Complex.normSq z=1) :
    (z^3).re=4*z.re^3-3*z.re := by
  have E : (z^3).re=z.re^3-3*z.re*z.im^2 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
    ring
  rw [Complex.normSq_apply] at h
  have Y : z.im^2=1-z.re^2 := by nlinarith only [h]
  rw [E,Y]
  ring

private theorem fourth_real (z : ℂ) (h : Complex.normSq z=1) :
    (z^4).re=8*z.re^4-8*z.re^2+1 := by
  have E : (z^4).re=z.re^4-6*z.re^2*z.im^2+(z.im^2)^2 := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
    ring
  rw [Complex.normSq_apply] at h
  have Y : z.im^2=1-z.re^2 := by nlinarith only [h]
  rw [E,Y]
  ring

noncomputable def mean (a : G) := gauss (star a)/gauss a
noncomputable def meanW (p : ℕ) (a : G) : ℚ := ((a^4).re:ℚ)/(p:ℚ)^2

private theorem mean_square_rep {p : ℕ} (hp : p≠0) {a : G} (na : normZ a=p) :
    (mean a)^2 = gauss (star (a^4))/(p:ℂ)^2 := by
  have pn : (p:ℂ)≠0 := by exact_mod_cast hp
  have n : gauss a*gauss (star a)=(p:ℂ) := by rw [gauss_norm,na,Int.cast_natCast]
  have an := left_ne_zero_of_mul (n.symm ▸ pn : gauss a*gauss (star a)≠0)
  have bn := right_ne_zero_of_mul (n.symm ▸ pn : gauss a*gauss (star a)≠0)
  rw [mean,star_pow,map_pow,←n]
  field_simp [an,bn]

private theorem mean_square_norm {p : ℕ} (hp : p≠0) {a : G} (na : normZ a=p) :
    Complex.normSq (mean a ^ 2)=1 := by
  have p0 : (p:ℝ)≠0 := by exact_mod_cast hp
  rw [mean_square_rep hp na,Complex.normSq_div,gauss_normSq,normZ_star,normZ_pow,na,
    map_pow]
  simp only [Complex.normSq_apply,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
    Int.cast_pow,Int.cast_natCast]
  rw [←pow_two,←pow_mul]
  exact div_self (pow_ne_zero _ p0)

private theorem mean_square_re {p : ℕ} (hp : p≠0) {a : G} (na : normZ a=p) :
    (mean a ^ 2).re = (meanW p a:ℝ) := by
  rw [mean_square_rep hp na,←Complex.ofReal_natCast,←Complex.ofReal_pow,
    Complex.div_ofReal_re,gauss_re]
  simp only [meanW,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_natCast,Zsqrtd.re_star]

theorem mean_power_re {p : ℕ} (hp : p≠0) {a : G} (na : normZ a=p) :
    (mean a^6).re=(cheb3 (meanW p a):ℝ) ∧ (mean a^8).re=(cheb4 (meanW p a):ℝ) := by
  have re := mean_square_re hp na
  have u := mean_square_norm hp na
  constructor
  · rw [show 6=2*3 by decide,pow_mul,cube_real _ u,re]
    simp [cheb3]
  · rw [show 8=2*4 by decide,pow_mul,fourth_real _ u,re]
    simp [cheb4]

theorem mean_sines {p : ℕ} (hp : p.Prime) (po : p%2=1) {a : G} (na : normZ a=p) :
    (∃ s : ℚ, s≠0 ∧ s^2=1-cheb3 (meanW p a)^2) ∧
    (∃ s : ℚ, s≠0 ∧ s^2=1-cheb4 (meanW p a)^2) := by
  obtain ⟨P⟩ := component hp po na
  have obtain_sine (m : ℕ) (hm : 0 < m)
      {x : ℚ} (rx : ((mean a^2)^m).re=(x:ℝ)) :
      ∃ s : ℚ, s≠0 ∧ s^2=1-x^2 := by
    let s : ℚ := ((star (a^(2*m*2))).im:ℚ)/(p:ℚ)^(2*m)
    have sr : (((mean a^2)^m).im:ℝ)=(s:ℝ) := by
      rw [mean_square_rep hp.ne_zero na,div_pow,←map_pow,←pow_mul,←Complex.ofReal_natCast,
        ←Complex.ofReal_pow,Complex.div_ofReal_im,gauss_im]
      rw [←star_pow,←pow_mul,show 4*m=2*m*2 by omega]
      simp only [s,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_natCast]
    refine ⟨s,?_ ,?_⟩
    · have h := (AuditStageOne.axes_of_factor hp (w:=1) P (2*m) (by omega) (by simp)).2
      have axes : (a^(2*m*2)).im≠0 := by
        simpa only [mul_one,←pow_mul] using h
      have pos : 0<(p:ℚ) := by exact_mod_cast hp.pos
      exact div_ne_zero (by simpa only [Zsqrtd.im_star,neg_ne_zero,Int.cast_ne_zero] using axes)
        (pow_ne_zero _ pos.ne')
    · have N : Complex.normSq ((mean a^2)^m)=1 := by
        rw [map_pow,mean_square_norm hp.ne_zero na,one_pow]
      rw [Complex.normSq_apply,rx,sr] at N
      exact_mod_cast (show (s:ℝ)^2=1-(x:ℝ)^2 by nlinarith only [N])
  obtain ⟨L,R⟩ := mean_power_re hp.ne_zero na
  exact ⟨obtain_sine 3 (by decide) (by simpa only [←pow_mul] using L),
    obtain_sine 4 (by decide) (by simpa only [←pow_mul] using R)⟩

#print axioms fourth_re_free
#print axioms fourth_re_bound
#print axioms unit_pair_conic
#print axioms mean_power_re
#print axioms mean_sines
end ThreePrimeResidual.MagicNumbers

