import MagicSquareResearch.EFEExceptionalBounds

/-! Simultaneous constraints in the two different exceptional components. -/
namespace ThreePrimeResidual.EFEExceptional

abbrev Oriented (m : Matrix) (o : Orientation) (a b c : G) :=
  Signed o (offset (w0 a b c)) (offset (w1 m a b c))
    (offset (w2 m a b c)) (offset (w3 m a b c))

theorem reduced_p {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) {a b c : G} (P : Component p a)
    (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (m : Matrix) (o : Orientation) (h : Oriented m o a b c) :
    ∃ x y, x*P.f (star b)=P.f b ∧ y*P.f (star c)=P.f c ∧
      Signed o 1 (pCorner m x y) 0 (pEdge m x y) := by
  have B := (norm_units hp hq pq nb P.f).2
  have C := (norm_units hp hr pr nc P.f).2
  obtain ⟨x,hx⟩ := unit_ratio B
  obtain ⟨y,hy⟩ := unit_ratio C
  exact ⟨x,y,hx,hy,at_p m o P h B C hx hy⟩

theorem reduced_r {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) {a b c : G} (R : Component r c)
    (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ))
    (m : Matrix) (o : Orientation) (h : Oriented m o a b c) :
    ∃ u x, u*R.f (star a)=R.f a ∧ x*R.f (star b)=R.f b ∧
      Signed o 1 (rCorner m u x) (rEdge2 m u x) (rEdge3 m u x) := by
  have A := (norm_units hr hp pr.symm na R.f).2
  have B := (norm_units hr hq qr.symm nb R.f).2
  obtain ⟨u,hu⟩ := unit_ratio A
  obtain ⟨x,hx⟩ := unit_ratio B
  exact ⟨u,x,hu,hx,at_r m o R h A B hu hx⟩

theorem ratio_pow {R : Type*} [CommRing R] (f : G →+* R) {b : G} {x : R}
    (hx : x*f (star b)=f b) (d : ℕ) :
    f (b^d) = x^d * f (star (b^d)) := by
  rw [star_pow,map_pow,map_pow,←mul_pow,hx]

theorem real_dvd_of_neg {s : ℕ} (hs : s.Prime) (odd : s%2=1)
    (f : G →+* ZMod (s^2)) {z : G} (hz : f z= -f (star z)) :
    (↑(s^2):ℤ) ∣ z.re := by
  have id : z+star z= (2:G)*(z.re:ℤ) := by
    ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  have eq := congrArg f id
  simp only [map_add,map_mul,map_ofNat,map_intCast,hz,neg_add_cancel] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((two_unit hs odd).mul_right_inj.mp (by simpa using eq.symm))

theorem imag_dvd_of_eq {s : ℕ} (hs : s.Prime) (odd : s%2=1)
    (f : G →+* ZMod (s^2)) {z : G} (hz : f z=f (star z)) :
    (↑(s^2):ℤ) ∣ z.im := by
  let I : G := ⟨0,1⟩
  have II : I * (-I)=1 := by decide
  have fi : IsUnit (f I) := IsUnit.of_mul_eq_one (f (-I))
    (by simpa only [map_mul,map_one] using congrArg f II)
  have id : z-star z=(2:G)*I*(z.im:ℤ) := by
    ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  have eq := congrArg f id
  simp only [map_sub,map_mul,map_ofNat,map_intCast,hz,sub_self] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (((two_unit hs odd).mul fi).mul_right_inj.mp (by simpa using eq.symm))

private theorem joint_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p≠r)
    {k : ℤ} (P : (↑(p^2):ℤ) ∣ k) (R : (↑(r^2):ℤ) ∣ k) :
    (↑((p*r)^2):ℤ) ∣ k := by
  have P' := Int.natAbs_dvd_natAbs.mpr P
  have R' := Int.natAbs_dvd_natAbs.mpr R
  rw [Int.natAbs_natCast] at P' R'
  have k' := (Nat.coprime_pow_primes 2 2 hp hr pr).mul_dvd_of_dvd_of_dvd P' R'
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_natCast,mul_pow] using k'

private theorem sign_cases {t : ℤ} (ht : t^2=1) : t=1 ∨ t= -1 := by
  have F : (t-1)*(t+1)=0 := by linear_combination ht
  rcases mul_eq_zero.mp F with H|H <;> omega

/-- In 0101/00*1 the two places constrain the same real or imaginary
coordinate. This uses the shared relative corner sign. -/
theorem third_joint_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (h : Oriented .third o a b c) : p*r≤q := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr ro nc
  obtain ⟨xp,yp,hxp,_,hP⟩ := reduced_p hp hq hr pq pr P nb nc .third o h
  obtain ⟨ur,xr,_,hxr,hR⟩ := reduced_r hp hq hr pr qr R na nb .third o h
  have hP1 : xp^4= -(o.delta:ZMod (p^2)) := (sum_edge_zero o hP).1
  have hR1 : xr^4= -(o.delta:ZMod (r^2)) := (sum_edge_zero o hR).1
  have EP := ratio_pow P.f hxp 4
  have ER := ratio_pow R.f hxr 4
  rw [hP1] at EP
  rw [hR1] at ER
  let : NeZero q := ⟨hq.ne_zero⟩
  have zero : Q.f (b^4)=0 := by
    rw [map_pow,show 4=2*2 by decide,pow_mul,Q.kill]; simp
  have unit : IsUnit (Q.f (star (b^4))) := by simpa only [star_pow,map_pow] using Q.other.pow 4
  apply corner_height nb (coords_nonzero Q.f zero unit hq.one_lt)
  rcases sign_cases o.delta_sq with H|H
  · left
    apply joint_dvd hp hr pr
    · exact real_dvd_of_neg hp po P.f (by simpa [H] using EP)
    · exact real_dvd_of_neg hr ro R.f (by simpa [H] using ER)
  · right
    apply joint_dvd hp hr pr
    · exact imag_dvd_of_eq hp po P.f (by simpa [H] using EP)
    · exact imag_dvd_of_eq hr ro R.f (by simpa [H] using ER)

/-- In 0011/01*0 and 0101/01*0 the same doubled sign gives
a single norm divisible by both exceptional primes squared. -/
theorem first_fourth_joint_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    {m : Matrix} (chosen : m=.first ∨ m=.fourth) (o : Orientation)
    (h : Oriented m o a b c) : p*r≤3*q^2 := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  obtain ⟨xp,yp,hxp,_,hP⟩ := reduced_p hp hq hr pq pr P nb nc m o h
  obtain ⟨ur,xr,_,hxr,hR⟩ := reduced_r hp hq hr pr qr R na nb m o h
  have pd : pEdge m xp yp=2*(o.eta:ZMod (p^2)) := (sum_edge_zero o hP).2
  have rd : rEdge3 m ur xr=2*(o.eta:ZMod (r^2)) := by
    rcases chosen with H|H <;> subst m <;> exact (sum_edge_zero o hR).2
  have hxp4 : xp^4=2*(o.eta:ZMod (p^2)) := by
    rcases chosen with H|H <;> subst m <;> exact pd
  have hxr4 : xr^4=2*(o.eta:ZMod (r^2)) := by
    rcases chosen with H|H <;> subst m <;> exact rd
  let z := 2*star (b^4)-(o.eta:G)*star (star (b^4))
  have vanish {s : ℕ} (f : G →+* ZMod (s^2)) {x : ZMod (s^2)}
      (hx : x*f (star b)=f b) (h4 : x^4=2*(o.eta:ZMod (s^2))) : f z=0 := by
    have H := ratio_pow f hx 4
    rw [h4] at H
    have E : (o.eta:ZMod (s^2))^2=1 := sign_sq o.eta o.eta_sq
    simp only [z,map_sub,map_mul,map_ofNat,map_intCast,star_star,H]
    linear_combination -2*f (star (b^4))*E
  have qpos : (0:ℤ)<q := by exact_mod_cast hq.pos
  have nz : normZ (star (b^4))=(q:ℤ)^4 := by rw [normZ_star,normZ_pow,nb]
  have hpos : 0<normZ (star (b^4)) := by rw [nz]; exact pow_pos qpos _
  obtain ⟨pos,upper⟩ := skew_norm hpos o.eta_sq
  rw [nz] at upper
  have low := Int.le_of_dvd (show 0<normZ z from pos)
    (joint_dvd hp hr pr (norm_div P.f (vanish P.f hxp hxp4)) (norm_div R.f (vanish R.f hxr hxr4)))
  have S : ((p:ℤ)*r)^2 ≤ 9*(q:ℤ)^4 := by
    push_cast at low
    exact low.trans upper
  have limit : (p:ℤ)*r ≤ 3*(q:ℤ)^2 := by
    by_contra! H
    have L := mul_self_lt_mul_self (show (0:ℤ)≤3*(q:ℤ)^2 by positivity) H
    nlinarith only [L,S]
  exact_mod_cast limit

#print axioms third_joint_bound
#print axioms first_fourth_joint_bound
end ThreePrimeResidual.EFEExceptional

