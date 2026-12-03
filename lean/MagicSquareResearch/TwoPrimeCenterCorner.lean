import MagicSquareResearch.ThreePrimeBinaryComparison

/-! A corner exception in a two-block layout forces an excessive quotient modulo p². -/
namespace TwoPrimeCenter

open ThreePrimeResidual

theorem norm_product (z : G) : z*star z=(normZ z:G) := by
  rw [normZ_eq, Zsqrtd.norm_eq_mul_conj]

theorem real_star {z : G} (h : z.im=0) : star z=z := by
  ext <;> simp [Zsqrtd.re_star,Zsqrtd.im_star,h]

private theorem norm_sub_add (v w : G) :
    normZ (v+w)+normZ (v-w)=2*(normZ v+normZ w) := by
  simp [normZ,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
  ring

private theorem residue_quotient {p : ℕ} (pPrime : p.Prime) (pOdd : p%2=1)
    (f : G →+* ZMod (p^2)) {A T D E F : G} {Q m : ℤ}
    (qUnit : ¬(p:ℤ) ∣ Q)
    (Ak : f A=0) (Au : IsUnit (f (star A)))
    (Tk : f T=0) (Tk' : f (star T)=0)
    (dNorm : normZ D=Q^4) (eNorm : normZ E=Q^4) (fNorm : normZ F=Q^4)
    (first : (2*T-A*(E+F)).im=0)
    (eq : 2*D=E-F+(m:G)*star A) : (p:ℤ)^2 ∣ m := by
  let U := E+F
  let V := E-F
  have two : IsUnit (2 : ZMod (p^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pPrime (d:=2) (by decide) (a:=2)).2
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := pPrime.two_le
    omega
  have hU : f (star U)=0 := by
    have H := congrArg f (real_star first)
    simp only [star_sub,star_mul,star_ofNat,map_sub,map_mul,map_ofNat,Tk,Tk',Ak,zero_mul,mul_zero,
      zero_sub] at H
    apply Au.mul_right_cancel
    have K : f (star U)*f (star A)=0 := neg_eq_zero.mp (by simpa only [U,neg_zero] using H)
    simpa only [zero_mul] using K
  have Norm (z : G) : f z * f (star z) = ((normZ z:ℤ):ZMod (p^2)) := by
    simpa only [map_mul,map_intCast] using congrArg f (norm_product z)
  have hsum : f V*f (star V) = (2:ZMod (p^2))^2*(Q:ZMod (p^2))^4 := by
    have H := congrArg (fun z : ℤ => (z:ZMod (p^2))) (norm_sub_add E F)
    change ((normZ U+normZ V:ℤ):ZMod (p^2))=((2*(normZ E+normZ F):ℤ):ZMod (p^2)) at H
    rw [eNorm,fNorm,Int.cast_add,←Norm U,←Norm V,hU,mul_zero,zero_add] at H
    push_cast at H
    linear_combination H
  have vUnit : IsUnit (f (star V)) :=
    isUnit_of_mul_isUnit_right (hsum ▸ (two.pow 2).mul ((intUnit pPrime qUnit).pow 4))
  have ortho : U*star V+V*star U=0 := by
    calc U*star V+V*star U=2*(E*star E-F*star F) := by
           simp only [U,V,star_add,star_sub]; ring
         _=0 := by rw [norm_product E,norm_product F,eNorm,fNorm,sub_self,mul_zero]
  have hU' : f U=0 := by
    have H := congrArg f ortho
    simp only [map_add,map_mul,map_zero,hU,mul_zero,add_zero] at H
    apply vUnit.mul_right_cancel
    simpa using H
  have eqF : f (2*D)=f V + (m:ZMod (p^2))*f (star A) := by
    simpa only [V,map_add,map_mul,map_intCast] using congrArg f eq
  have eqG : f (star (2*D))=f (star V) := by
    rw [eq]
    change f (star (V+(m:G)*star A))=_
    simp only [star_add,star_mul,star_star,map_add,map_mul,Ak,zero_mul,add_zero]
  have M : (m:ZMod (p^2))*f (star A)*f (star V)=0 := by
    have H := Norm (2*D)
    rw [eqF,eqG,normZ_mul,show normZ (2:G)=4 by decide,dNorm,add_mul,hsum] at H
    push_cast at H
    linear_combination H
  have mzero : (m:ZMod (p^2))=0 := by
    apply Au.mul_right_cancel
    apply vUnit.mul_right_cancel
    simpa only [zero_mul] using M
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m (p^2)).mp mzero

private theorem real_quotient {A H : G} (a : normZ A≠0)
    (cop : IsCoprime A (star A)) (real : (A*H).im=0) :
    ∃ m : ℤ, H=(m:G)*star A := by
  have d : star A ∣ A*H := by
    rw [←real_star real,star_mul]
    exact dvd_mul_left _ _
  obtain ⟨C,hC⟩ := cop.symm.dvd_of_dvd_mul_left d
  have L : A*H=(normZ A:G)*C := by rw [hC,←mul_assoc,norm_product]
  have im : C.im=0 := by
    have h := congrArg Zsqrtd.im L
    simp only [real,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left a
  refine ⟨C.re,?_⟩
  rw [hC,mul_comm]
  congr 1
  ext <;> simp [im]

private theorem real_cap {z : G} {L : ℤ} (pos : 0≤L) (h : normZ z=L^2) :
    |z.re| ≤ L := by
  by_contra! hle
  have H := mul_pos (sub_pos.mpr hle) (show 0 < |z.re|+L by omega)
  change z.re^2+z.im^2=L^2 at h
  nlinarith only [H,h,sq_abs z.re,sq_nonneg z.im]

/-- Orient the three regular columns with their common extreme square A.
An exceptional corner divisible by the rational p² contradicts the height
bound from the other regular triple. -/
theorem corner_excluded {p : ℕ} (pPrime : p.Prime) (pOdd : p%2=1) (pFloor : 5≤p)
    (f : G →+* ZMod (p^2)) {A T D E F : G} {P Q : ℤ}
    (posP : 0<P) (posQ : 0<Q) (qUnit : ¬(p:ℤ) ∣ Q)
    (cop : IsCoprime A (star A)) (Ak : f A=0) (Au : IsUnit (f (star A)))
    (Tk : f T=0) (Tk' : f (star T)=0)
    (aNorm : normZ A=P^4) (dNorm : normZ D=Q^4) (eNorm : normZ E=Q^4) (fNorm : normZ F=Q^4)
    (first : (2*T-A*(E+F)).im=0) (second : (A*(2*D-(E-F))).im=0)
    (distinct : |(A*E).im|≠|(A*F).im|) (height : Q^2<3*P^2) : False := by
  obtain ⟨m, M⟩ := real_quotient (A:=A) (H:=2*D-(E-F)) (by rw [aNorm]; positivity) cop second
  have E' : 2*D=E-F+(m:G)*star A := by linear_combination M
  have mDiv := residue_quotient pPrime pOdd f qUnit Ak Au Tk Tk' dNorm eNorm fNorm first E'
  have nz : m≠0 := by
    intro hz
    have K : 2*D=E-F := by simpa [hz] using E'
    have h : normZ (E-F)=4*Q^4 := by
      rw [←K,normZ_mul,show normZ (2:G)=4 by decide,dNorm]
    have n : normZ (E+F)=0 := by linarith only [norm_sub_add E F,eNorm,fNorm,h]
    have z : E+F=0 := by
      rw [normZ_eq,GaussianInt.norm_eq_zero] at n
      exact n
    have ha : F= -E := by linear_combination z
    apply distinct
    simp only [ha,mul_neg,Zsqrtd.im_neg,abs_neg]
  have mulEq : 2*(A*D)-(A*E-A*F)=(m:G)*(normZ A:G) := by
    calc 2*(A*D)-(A*E-A*F) = A*(2*D-(E-F)) := by ring
         _ = _ := by rw [M,←norm_product]; ring
  have int_re (n : ℤ) (z : G) : ((n:G)*z).re=n*z.re := by
    simp [Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  have re : 2*(A*D).re-((A*E).re-(A*F).re)=m*normZ A := by
    have H := congrArg Zsqrtd.re mulEq
    change ((((2:ℤ):G)*(A*D))-(A*E-A*F)).re=((m:G)*(normZ A:G)).re at H
    simpa only [Zsqrtd.re_sub,int_re,Zsqrtd.re_intCast] using H
  have cap (z : G) (zn : normZ z=Q^4) : |(A*z).re| ≤ P^2*Q^2 := by
    apply real_cap (by positivity)
    rw [normZ_mul,aNorm,zn]
    ring
  have capD := abs_le.mp (cap D dNorm)
  have capE := abs_le.mp (cap E eNorm)
  have capF := abs_le.mp (cap F fNorm)
  have bd : |m*normZ A|≤4*(P^2*Q^2) := by
    apply abs_le.mpr
    rw [←re]
    omega
  rw [abs_mul,aNorm,abs_of_nonneg (by positivity : 0≤P^4)] at bd
  have bm : |m|<12 := by
    have H := mul_lt_mul_of_pos_right height (show 0<4*P^2 by positivity)
    apply lt_of_mul_lt_mul_right (a:=P^4) _ (by positivity : 0≤P^4)
    nlinarith only [bd,H]
  have low := Int.le_of_dvd (abs_pos.mpr nz) (show (p:ℤ)^2 ∣ |m| by rwa [dvd_abs])
  have pLow : (5:ℤ)≤p := by exact_mod_cast pFloor
  have pp := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) pLow 2
  omega

#print axioms corner_excluded
end TwoPrimeCenter
