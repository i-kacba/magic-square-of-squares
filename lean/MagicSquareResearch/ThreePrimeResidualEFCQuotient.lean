import MagicSquareResearch.ThreePrimeResidualEFCPhase
import MagicSquareResearch.ThreePrimeResidualEFCAxis

/-! A small integral Gaussian quotient connects the two center-prime reductions. -/
namespace ThreePrimeResidual.EFC

def skewTerm (k : ℕ) (plus : Bool) (z : G) : G :=
  if plus then z + k*star z else z - k*star z

theorem skew_norm (k : ℕ) (s : Bool) (z : G) :
    normZ (skewTerm k s z) =
    if s then ((k:ℤ)+1)^2*z.re^2+((k:ℤ)-1)^2*z.im^2
    else ((k:ℤ)-1)^2*z.re^2+((k:ℤ)+1)^2*z.im^2 := by
  cases s <;> simp [normZ,skewTerm,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

private theorem skew_bounds (k : ℕ) (hk : 2≤k) (s : Bool) (z : G) (pos : 0<normZ z) :
    0<normZ (skewTerm k s z) ∧ normZ (skewTerm k s z)≤((k:ℤ)+1)^2*normZ z := by
  have K : (2:ℤ)≤k := by exact_mod_cast hk
  have le : ((k:ℤ)-1)^2≤((k:ℤ)+1)^2 := by nlinarith
  have one : (1:ℤ)≤((k:ℤ)-1)^2 := by nlinarith
  have A := mul_le_mul_of_nonneg_right le (sq_nonneg z.re)
  have B := mul_le_mul_of_nonneg_right le (sq_nonneg z.im)
  have X := mul_le_mul_of_nonneg_right one (sq_nonneg z.re)
  have Y := mul_le_mul_of_nonneg_right one (sq_nonneg z.im)
  unfold normZ at pos
  cases s <;> rw [skew_norm] <;> simp only [Bool.false_eq_true,if_false,if_true,normZ] <;>
    constructor <;> nlinarith only [pos,A,B,X,Y]

private theorem integral_of_vanish {p : ℕ} (hp : p.Prime) (po : p%2=1)
    (f : G →+* ZMod (p^2)) {z : G} (h : f z=0) (hs : f (star z)=0) :
    ∃ l : G, z=(↑(p^2):G)*l := by
  have two : IsUnit (2 : ZMod (p^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (d:=2) (a:=2) (by decide)).2
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := hp.two_le
    omega
  let I : G := ⟨0,1⟩
  have ii : I*(-I)=1 := by decide
  have fi := IsUnit.of_mul_eq_one (f (-I)) (by simpa only [map_mul,map_one] using congrArg f ii)
  have re : z+star z=(2:G)*(z.re:ℤ) := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have im : z-star z=(2:G)*I*(z.im:ℤ) := by ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have H := congrArg f re
  have J := congrArg f im
  simp only [map_add,map_sub,map_mul,map_ofNat,map_intCast,h,hs,add_zero,sub_zero] at H J
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (two.mul_right_inj.mp (by simpa using H.symm))
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((two.mul fi).mul_right_inj.mp (by simpa using J.symm))
  exact ⟨⟨x,y⟩,by ext <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,zero_mul,add_zero,mul_zero,hx,hy]⟩

private theorem gaussian_division {p : ℕ} (hp : p.Prime) (po : p%2=1) {a z : G}
    (na : normZ a=(p:ℤ)) (P : Component p a) (h : P.f z=0) :
    ∃ l : G, z=a^2*l := by
  have np : normZ a ≠ 0 := by rw [na]; exact_mod_cast hp.ne_zero
  have az : star a ≠ 0 := by intro H; apply np; rw [←normZ_star,H]; rfl
  have e : (p:G)=a*star a := by
    have cast := congrArg (fun x : ℤ => (x:G)) na.symm
    simpa only [Int.cast_natCast,normZ_eq,Zsqrtd.norm_eq_mul_conj] using cast
  obtain ⟨l,H⟩ := integral_of_vanish hp po P.f
    (z:=z*(star a)^2) (by simp [h]) (by simp [P.kill])
  refine ⟨l,mul_right_cancel₀ (pow_ne_zero 2 az) ?_⟩
  calc z*(star a)^2=(↑(p^2):G)*l := H
       _ = (a^2*l)*(star a)^2 := by rw [Nat.cast_pow,e]; ring

private theorem norm_div {s : ℕ} (f : G →+* ZMod (s^2)) {z : G} (h : f z=0) :
    (↑(s^2):ℤ) ∣ normZ z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have e : (↑(normZ z):G)=z*star z := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have H := congrArg f e
  change f ((normZ z:ℤ):G) = _ at H
  simpa only [map_intCast,map_mul,h,zero_mul] using H

private theorem cube_pm {A B X Y : ZMod (n^2)} (unit : IsUnit B)
    (ax : PM (A^6) (B^6)) (h : PM (A^2*X) (2*(B^2*Y))) :
    PM (X^3) (8*Y^3) := by
  apply pm_cancel (unit.pow 6)
  rcases ax with ax|ax <;> rcases h with h|h <;> have H := congrArg (fun z : ZMod (n^2) => z^3) h
  · left; linear_combination H-X^3*ax
  · right; linear_combination H-X^3*ax
  · right; linear_combination -H+X^3*ax
  · left; linear_combination -H+X^3*ax

/-- The quotient of the skew expression by the oriented Gaussian square
above p is integral. Cubing and reducing at r removes a by the axis
relation and forces a nonzero norm of size at most 81 N(l)^3. -/
theorem effective {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    (po : p%2=1) (ro : r%2=1) {a c : G} (na : normZ a=(p:ℤ)) (nc : normZ c=(r:ℤ))
    (P : Component p a) (R : Component r c)
    (s4 : PM (P.f (c^4)) (2*P.f (star (c^4))))
    (a6 : PM (R.f (a^6)) (R.f (star (a^6)))) :
    ∃ s l, skewTerm 2 s (c^4)=a^2*l ∧ 0<normZ l ∧ normZ l≤81 ∧ r≤6561 ∧
      ∃ u, (↑(r^2):ℤ) ∣ normZ (skewTerm 8 u (l^3)) := by
  have z : ∃ s, P.f (skewTerm 2 s (c^4))=0 := by
    rcases s4 with h|h
    · exact ⟨false,by simp [skewTerm,h,map_ofNat]⟩
    · exact ⟨true,by simp [skewTerm,h,map_ofNat]⟩
  obtain ⟨s,z⟩ := z
  obtain ⟨l,L⟩ := gaussian_division hp po na P z
  have nrm := congrArg normZ L
  simp only [normZ_mul,normZ_pow,na] at nrm
  have cn : normZ (c^4)=(r:ℤ)^4 := by rw [normZ_pow,nc]
  have rr : (0:ℤ)<r := by exact_mod_cast hr.pos
  have kb := skew_bounds 2 (by decide) s (c^4) (by rw [cn]; positivity)
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have pos : 0<normZ l := by
    have H := nrm ▸ kb.1
    exact pos_of_mul_pos_right H (sq_nonneg _)
  let : NeZero p := ⟨hp.ne_zero⟩
  have zero6 : P.f (a^6)=0 := by rw [map_pow,show 6=2*3 by decide,pow_mul,P.kill]; simp
  have nz := coords_nonzero P.f zero6 (by simpa only [star_pow,map_pow] using P.other.pow 6) hp.one_lt
  have ah := axis_height hr ro na nz (diff_coords hr ro R.f a6)
  have square := mul_self_le_mul_self (sq_nonneg (r:ℤ)) ah
  have cap : normZ l ≤ 81 := by
    apply le_of_mul_le_mul_left (a:=(p:ℤ)^2) _ (pow_pos pp 2)
    rw [cn] at kb
    norm_num at kb
    nlinarith only [kb.2,nrm,square]
  have r4 : R.f (c^4)=0 := by rw [map_pow,show 4=2*2 by decide,pow_mul,R.kill]; simp
  have sk : PM (R.f (a^2*l)) (2*R.f (star (a^2*l))) := by
    rw [←L]; cases s <;> simp [skewTerm,r4,PM,map_ofNat,mul_comm]
  have phase := cube_pm (norm_units hr hp pr.symm na R.f).2
    (by simpa only [star_pow,map_pow] using a6)
    (by simpa only [star_mul,star_pow,map_mul,map_pow,mul_comm (R.f (star l))] using sk)
  have zz : ∃ t, R.f (skewTerm 8 t (l^3))=0 := by
    change PM (R.f l^3) (8*R.f (star l)^3) at phase
    rcases phase with h|h
    · exact ⟨false,by simp [skewTerm,h,map_ofNat]⟩
    · exact ⟨true,by simp [skewTerm,h,map_ofNat]⟩
  obtain ⟨t,tz⟩ := zz
  have dg := norm_div R.f tz
  have upper := skew_bounds 8 (by decide) t (l^3) (by rw [normZ_pow]; positivity)
  have lower := Int.le_of_dvd upper.1 dg
  have cub : normZ l^3≤(81:ℤ)^3 := by gcongr
  rw [normZ_pow] at upper
  norm_num at upper
  push_cast at lower
  refine ⟨s,l,L,pos,cap,?_,t,dg⟩
  have le : (r:ℤ)^2 ≤ 6561^2 := by nlinarith only [lower,upper.2,cub]
  exact_mod_cast (show (r:ℤ)≤6561 by nlinarith)

#print axioms effective
end ThreePrimeResidual.EFC
