import MagicSquareResearch.EFEExceptionalPhase
import MagicSquareResearch.ThreePrimeResidualHeight

/-! Conditional exclusion of the negative relative corner sign for the
second matrix, using its two exceptional components. -/
namespace ThreePrimeResidual.EFEExceptional

theorem unit_ratio {R : Type*} [CommRing R] {a b : R} (ub : IsUnit b) :
    ∃ x, x*b=a := by
  obtain ⟨v,rfl⟩ := ub
  exact ⟨a*↑v⁻¹,by simp [mul_assoc]⟩

theorem two_unit {s : ℕ} (hs : s.Prime) (odd : s%2=1) :
    IsUnit (2 : ZMod (s^2)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=2)).2
  intro h
  have := Nat.le_of_dvd (by decide : 0<2) h
  have := hs.two_le
  omega

private theorem four_to_two {s : ℕ} (hs : s.Prime) (odd : s%2=1)
    {x : ZMod (s^2)} (h : x^4=1) : PM (x^2) 1 := by
  have product : (x^2-1)*(x^2+1)=0 := by linear_combination h
  let : Fact s.Prime := ⟨hs⟩
  let : NeZero (s^2) := ⟨pow_ne_zero _ hs.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self s (by decide : 2≠0)) (ZMod s)
  have lift_unit (z : ZMod (s^2)) (hz : f z≠0) : IsUnit z := by
    have H : (z.val : ZMod s)≠0 := by
      simpa only [f,ZMod.natCast_val,ZMod.castHom_apply] using hz
    have hnd : ¬s ∣ z.val := fun d => H ((ZMod.natCast_eq_zero_iff ..).2 d)
    simpa [ZMod.cast_id] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (by decide) (a:=z.val)).2 hnd
  by_cases hn : f (x^2-1)=0
  · have u : IsUnit (x^2+1) := by
      apply lift_unit
      intro hk
      have hsum : f (x^2+1)-f (x^2-1)=f 2 := by
        rw [←map_sub]
        congr 1
        ring
      rw [hk,hn,map_ofNat,sub_zero] at hsum
      exact ((two_unit hs odd).map f).ne_zero (by simpa only [map_ofNat] using hsum.symm)
    exact Or.inl (sub_eq_zero.mp (u.mul_left_inj.mp (by simpa using product)))
  · have u := lift_unit _ hn
    exact Or.inr (eq_neg_of_add_eq_zero_left (u.mul_right_inj.mp (by simpa using product)))

private theorem prime_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    ¬ (p:ℤ) ∣ (q:ℤ) := by
  intro h
  have hn : p∣q := by exact_mod_cast h
  exact ne ((Nat.dvd_prime hq).mp hn |>.resolve_left hp.ne_one)

private theorem fourth_axis_height {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pr : p≠r) (po : p%2=1) {c : G} (nc : normZ c=(r:ℤ))
    (P : G →+* ZMod (p^2)) (C : Component r c)
    {y : ZMod (p^2)} (hy : y*P (star c)=P c) (h4 : y^4=1) :
    (p:ℤ)^4 ≤ 2*(r:ℤ) := by
  have hh : PM (P (c^2)) (P (star (c^2))) := by
    have hy2 := congrArg (fun z : ZMod (p^2) => z^2) hy
    simp only [mul_pow] at hy2
    rw [star_pow,map_pow,map_pow,←hy2]
    rcases four_to_two hp po h4 with H|H <;> simp [H,PM]
  let : NeZero r := ⟨hr.ne_zero⟩
  have nz : (c^2).re≠0 ∧ (c^2).im≠0 :=
    coords_nonzero C.f (by simpa using C.kill) (by simpa using C.other.pow 2) hr.one_lt
  simpa only [nc] using edge_height hp po (nc ▸ prime_not_dvd hp hr pr) nz
    (diff_coords hp po P hh)

theorem norm_div {s : ℕ} {z : G} (f : G →+* ZMod (s^2)) (hz : f z=0) :
    (↑(s^2):ℤ) ∣ normZ z := by
  have H : (↑(normZ z):G)=z*star z := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have F := congrArg f H
  rw [map_intCast,map_mul,hz,zero_mul] at F
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp F

theorem skew_norm {z : G} (nz : 0 < normZ z) {t : ℤ} (ht : t^2=1) :
    0 < normZ (2*z-(t:G)*star z) ∧ normZ (2*z-(t:G)*star z) ≤ 9*normZ z := by
  have re : (2*z-(t:G)*star z).re = (2-t)*z.re := by
    simp [Zsqrtd.re_mul]
    ring
  have im : (2*z-(t:G)*star z).im = (2+t)*z.im := by
    simp [Zsqrtd.im_mul]
    ring
  have factored : (t-1)*(t+1)=0 := by linear_combination ht
  change 0<(2*z-(t:G)*star z).re^2+(2*z-(t:G)*star z).im^2 ∧
    (2*z-(t:G)*star z).re^2+(2*z-(t:G)*star z).im^2 ≤ 9*normZ z
  rw [re,im]
  unfold normZ at nz ⊢
  rcases mul_eq_zero.mp factored with h|h
  · have : t=1 := by omega
    rw [this]
    constructor <;> nlinarith only [nz,sq_nonneg z.re,sq_nonneg z.im]
  · have : t = -1 := by omega
    rw [this]
    constructor <;> nlinarith only [nz,sq_nonneg z.re,sq_nonneg z.im]

private theorem skew_height {p r : ℕ} {a : G} {d : ℕ} (hp : 0<p)
    (na : normZ a=(p:ℤ)) (f : G →+* ZMod (r^2))
    {u : ZMod (r^2)} (hu : u*f (star a)=f a) {t : ℤ} (ht : t^2=1)
    (he : 2*u^d=(t:ZMod (r^2))) :
    (r:ℤ)^2 ≤ 9*(p:ℤ)^d := by
  have Z : f (2*a^d-(t:G)*star (a^d))=0 := by
    simp only [map_sub,map_mul,map_intCast,map_ofNat,map_pow,star_pow,←hu,mul_pow]
    linear_combination f (star a)^d * he
  have N : normZ (a^d)=(p:ℤ)^d := by rw [normZ_pow,na]
  have pos : 0 < normZ (a^d) := by rw [N]; positivity
  have ⟨hpos,hcap⟩ := skew_norm pos ht
  have H := Int.le_of_dvd hpos (norm_div f Z)
  rw [N] at hcap
  push_cast at H
  exact H.trans hcap

theorem square_not_two_five :
    ∀ x : ZMod 5, x^2 ≠ 2 ∧ x^2 ≠ -2 := by decide +kernel

/-- In 0011/010*, a negative relative corner sign is impossible. The other
relative corner sign is outside this exclusion. -/
theorem second_negative_excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (ho : o.delta = -1)
    (h : Signed o (offset (w0 a b c)) (offset (w1 .second a b c))
      (offset (w2 .second a b c)) (offset (w3 .second a b c))) : False := by
  have po : p%2=1 := by omega
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  have upb := (norm_units hp hq pq nb P.f).2
  have upc := (norm_units hp hr pr nc P.f).2
  have ura := (norm_units hr hp pr.symm na R.f).2
  have urb := (norm_units hr hq qr.symm nb R.f).2
  obtain ⟨xp,hxp⟩ := unit_ratio upb
  obtain ⟨yp,hyp⟩ := unit_ratio upc
  obtain ⟨ur,hur⟩ := unit_ratio ura
  obtain ⟨xr,hxr⟩ := unit_ratio urb
  obtain ⟨P1,P2⟩ := sum_edge_zero o (at_p .second o P h upb upc hxp hyp)
  obtain ⟨R1,R2⟩ := diff_edge_zero o (at_r .second o R h ura urb hur hxr)
  simp only [pCorner,pEdge,rCorner,rEdge2,ho,Int.cast_neg,Int.cast_one,neg_neg] at P1 P2 R1 R2
  have esq : (o.eps:ZMod (r^2))^2=1 := sign_sq o.eps o.eps_sq
  have relation : 2*(o.eps:ZMod (r^2))*ur^6=1 := by
    linear_combination -R1-ur^6*R2
  have h6 : 2*ur^6=(o.eps:ZMod (r^2)) := by
    linear_combination (o.eps:ZMod (r^2))*relation-2*ur^6*esq
  have lower := fourth_axis_height hp hr pr po nc P.f R hyp P1
  have upp := skew_height hp.pos na R.f hur o.eps_sq h6
  have upper : (r:ℤ) ≤ 3*(p:ℤ)^3 := by
    by_contra! hgt
    have H := mul_self_lt_mul_self (show (0:ℤ)≤3*(p:ℤ)^3 by positivity) hgt
    nlinarith only [H,upp]
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have pos : (0:ℤ) < (p:ℤ)^3 := pow_pos pp _
  have cap : (p:ℤ)*(p:ℤ)^3 ≤ 6*(p:ℤ)^3 := by linarith only [lower,upper]
  have le : (p:ℤ)≤6 := le_of_mul_le_mul_right cap pos
  have pn : p≤6 := by exact_mod_cast le
  have p5 : p=5 := by have := hp.two_le; omega
  subst p
  let f := ZMod.castHom (by decide : 5∣5^2) (ZMod 5)
  have hSq : (f xp^2*f yp)^2=2*(o.eta:ZMod 5) := by
    have P := congrArg f P2
    simp only [map_mul,map_pow,map_ofNat,map_intCast] at P
    linear_combination P
  have factored : (o.eta-1)*(o.eta+1)=0 := by linear_combination o.eta_sq
  rcases mul_eq_zero.mp factored with h|h
  · have H : o.eta=1 := by omega
    apply (square_not_two_five (f xp^2*f yp)).1
    simpa [H] using hSq
  · have H : o.eta = -1 := by omega
    apply (square_not_two_five (f xp^2*f yp)).2
    simpa [H] using hSq


/-- In 0011/01*0, the negative relative corner sign would make a nonzero
level-eight skew norm at most 36 times the divisor prime squared. Schwarz's
gap theorem separately excludes this range. -/
theorem first_negative_small_skew {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (ho : o.delta = -1)
    (h : Signed o (offset (w0 a b c)) (offset (w1 .first a b c))
      (offset (w2 .first a b c)) (offset (w3 .first a b c))) :
    let N := normZ (2*a^8-((-o.eta:ℤ):G)*star (a^8))
    0 < N ∧ (↑(r^2):ℤ) ∣ N ∧ N ≤ 36*(r:ℤ)^2 := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  have upb := (norm_units hp hq pq nb P.f).2
  have upc := (norm_units hp hr pr nc P.f).2
  have ura := (norm_units hr hp pr.symm na R.f).2
  have urb := (norm_units hr hq qr.symm nb R.f).2
  obtain ⟨xp,hxp⟩ := unit_ratio upb
  obtain ⟨yp,hyp⟩ := unit_ratio upc
  obtain ⟨ur,hur⟩ := unit_ratio ura
  obtain ⟨xr,hxr⟩ := unit_ratio urb
  obtain ⟨P1,_⟩ := sum_edge_zero o (at_p .first o P h upb upc hxp hyp)
  obtain ⟨R1,R2⟩ := sum_edge_zero o (at_r .first o R h ura urb hur hxr)
  simp only [pCorner,rCorner,rEdge3,ho,Int.cast_neg,Int.cast_one,neg_neg] at P1 R1 R2
  have esq : (o.eta:ZMod (r^2))^2=1 := sign_sq o.eta o.eta_sq
  have relation : 2*(o.eta:ZMod (r^2))*ur^8= -1 := by
    linear_combination -R1-ur^8*R2
  have h8 : 2*ur^8= -(o.eta:ZMod (r^2)) := by
    linear_combination (o.eta:ZMod (r^2))*relation-2*ur^8*esq
  have Z : R.f (2*a^8-((-o.eta:ℤ):G)*star (a^8))=0 := by
    simp only [map_sub,map_mul,map_intCast,map_ofNat,map_pow,star_pow,Int.cast_neg,map_neg,←hur,mul_pow]
    linear_combination R.f (star a)^8 * h8
  have N : normZ (a^8)=(p:ℤ)^8 := by rw [normZ_pow,na]
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have pos : 0 < normZ (a^8) := by rw [N]; exact pow_pos pp _
  have tsq : (-o.eta)^2=1 := by simpa using o.eta_sq
  have ⟨hpos,hcap⟩ := skew_norm pos tsq
  have L := fourth_axis_height hp hr pr po nc P.f R hyp P1
  have H := mul_self_le_mul_self (show (0:ℤ) ≤ (p:ℤ)^4 by positivity) L
  rw [N] at hcap
  exact ⟨hpos,norm_div R.f Z,by nlinarith only [H,hcap]⟩

/-- In 0101/00*1 with a negative relative corner sign, each exceptional
prime squared divides a linear coordinate of the same generator b. -/
theorem third_negative_heights {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (ho : o.delta = -1)
    (h : Signed o (offset (w0 a b c)) (offset (w1 .third a b c))
      (offset (w2 .third a b c)) (offset (w3 .third a b c))) :
    (p:ℤ)^4 ≤ 2*(q:ℤ) ∧ (r:ℤ)^4 ≤ 2*(q:ℤ) := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr ro nc
  have upb := (norm_units hp hq pq nb P.f).2
  have upc := (norm_units hp hr pr nc P.f).2
  have ura := (norm_units hr hp pr.symm na R.f).2
  have urb := (norm_units hr hq qr.symm nb R.f).2
  obtain ⟨xp,hxp⟩ := unit_ratio upb
  obtain ⟨yp,hyp⟩ := unit_ratio upc
  obtain ⟨ur,hur⟩ := unit_ratio ura
  obtain ⟨xr,hxr⟩ := unit_ratio urb
  obtain ⟨P1,_⟩ := sum_edge_zero o (at_p .third o P h upb upc hxp hyp)
  obtain ⟨R1,_⟩ := sum_edge_zero o (at_r .third o R h ura urb hur hxr)
  simp only [pCorner,rCorner,ho,Int.cast_neg,Int.cast_one,neg_neg] at P1 R1
  exact ⟨fourth_axis_height hp hq pq po nb P.f Q hxp P1,
    fourth_axis_height hr hq qr.symm ro nb R.f Q hxr R1⟩

/-- The factor 3 is the bound in the existing primitive grid theorem. -/
theorem third_negative_of_balance {p q r : ℤ} (hp : 5 ≤ p) (hr : 0 < r)
    (hP : p^4 ≤ 2*q) (hR : r^4 ≤ 2*q)
    (balance : q^2 < 3*(p^2*r)^2) : False := by
  let M := max p r
  have pM : p≤M := le_max_left ..
  have rM : r≤M := le_max_right ..
  have pos : 0<M := by omega
  have hM : M^4 ≤ 2*q := by
    rcases le_total p r with h|h
    · simpa [M,max_eq_right h] using hR
    · simpa [M,max_eq_left h] using hP
  have H := mul_self_le_mul_self (show (0:ℤ) ≤ M^4 by positivity) hM
  have L : p^2*r ≤ M^3 := by
    calc
      p^2*r ≤ M^2*M := by gcongr
      _ = M^3 := by ring
  have J := mul_self_le_mul_self (show (0:ℤ) ≤ p^2*r by positivity) L
  have conflict : M^2*M^6 < 12*M^6 := by nlinarith only [H,J,balance]
  have small : M^2 < 12 := lt_of_mul_lt_mul_right conflict (le_of_lt (by positivity))
  have large : 5 ≤ M := hp.trans pM
  nlinarith only [small,large,sq_nonneg (M-5)]

#print axioms first_negative_small_skew
#print axioms third_negative_heights
#print axioms third_negative_of_balance


#print axioms second_negative_excluded
end ThreePrimeResidual.EFEExceptional

