import MagicSquareResearch.EFEExceptionalJoint
import MagicSquareResearch.EFEExceptionalSmallQuotient

/-! The negative relative corner sign for 0011/01*0 is impossible
by a small quotient certificate and an exact Gaussian phase comparison. -/
namespace ThreePrimeResidual.EFEExceptional

private theorem skew_axis_at_r {r : ℕ} (hr : r.Prime) (ro : r%2=1)
    {c z : G} (R : Component r c) (nc : normZ c=(r:ℤ)) (zero : R.f z=0)
    {k : ℤ} (hN : normZ z=(r:ℤ)^2*k) (small : k=1 ∨ k=9) :
    PM (z*star (c^2)) (star (z*star (c^2))) := by
  let w := z*star (c^2)
  have wf : R.f w=0 := by simp [w,zero]
  have ws : R.f (star w)=0 := by simp only [w,star_mul,star_star,map_mul,map_pow,R.kill,zero_mul]
  have rdiv := real_dvd_of_neg hr ro R.f (show R.f w= -R.f (star w) by simp [wf,ws])
  have idiv := imag_dvd_of_eq hr ro R.f (show R.f w=R.f (star w) by simp [wf,ws])
  obtain ⟨x,hx⟩ := rdiv
  obtain ⟨y,hy⟩ := idiv
  push_cast at hx hy
  have E : normZ w=(r:ℤ)^4*k := by
    rw [show w=z*star (c^2) from rfl,normZ_mul,normZ_star,normZ_pow,nc,hN]
    ring
  change w.re^2+w.im^2=(r:ℤ)^4*k at E
  rw [hx,hy] at E
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have nrm : x^2+y^2=k := by
    apply mul_left_cancel₀ (pow_ne_zero 4 (ne_of_gt rpos))
    calc
      (r:ℤ)^4*(x^2+y^2) = ((r:ℤ)^2*x)^2+((r:ℤ)^2*y)^2 := by ring
      _ = (r:ℤ)^4*k := E
  have shape : x^2+y^2=1 ∨ x^2+y^2=9 := nrm ▸ small
  change PM w (star w)
  rcases small_norm_axis shape with X|Y
  · right
    have wz : w.re=0 := by simp [hx,X]
    ext <;> simp [wz]
  · left
    have wz : w.im=0 := by simp [hy,Y]
    ext <;> simp [wz]

/-- The excluded sign follows from the actual EFE A columns. The
proof uses an arithmetic quotient bound and no external gap theorem. -/
theorem first_negative_excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (r4 : r%4=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (ho : o.delta = -1) (h : Oriented .first o a b c) : False := by
  have po : p%2=1 := by omega
  have ro : r%2=1 := by omega
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  obtain ⟨xp,yp,_,hyp,hP⟩ := reduced_p hp hq hr pq pr P nb nc .first o h
  obtain ⟨ur,xr,hur,_,hR⟩ := reduced_r hp hq hr pr qr R na nb .first o h
  obtain ⟨P1,P2⟩ := sum_edge_zero o hP
  obtain ⟨R1,R2⟩ := sum_edge_zero o hR
  simp only [pCorner,pEdge,rCorner,rEdge3,ho,Int.cast_neg,Int.cast_one,neg_neg] at P1 P2 R1 R2
  have etaSign : o.eta=1 ∨ o.eta= -1 := by
    have F : (o.eta-1)*(o.eta+1)=0 := by linear_combination o.eta_sq
    rcases mul_eq_zero.mp F with H|H <;> omega
  have p5 : p≠5 := by
    intro isFive
    subst p
    let f := ZMod.castHom (by decide : 5∣5^2) (ZMod 5)
    have hSq : (f xp^2)^2=2*(o.eta:ZMod 5) := by
      have D := congrArg f P2
      simp only [map_mul,map_pow,map_ofNat,map_intCast] at D
      linear_combination D
    rcases etaSign with E|E
    · exact (square_not_two_five (f xp^2)).1 (by simpa [E] using hSq)
    · exact (square_not_two_five (f xp^2)).2 (by simpa [E] using hSq)
  have esq : (o.eta:ZMod (r^2))^2=1 := sign_sq o.eta o.eta_sq
  have rel : 2*(o.eta:ZMod (r^2))*ur^8= -1 := by
    linear_combination -R1-ur^8*R2
  have h8 : 2*ur^8= -(o.eta:ZMod (r^2)) := by
    linear_combination (o.eta:ZMod (r^2))*rel-2*ur^8*esq
  let z := 2*a^8+(o.eta:G)*star (a^8)
  have zf : R.f z=0 := by
    simp only [z,map_add,map_mul,map_intCast,map_ofNat,map_pow,star_pow,←hur,mul_pow]
    linear_combination R.f (star a)^8 * h8
  have small : 0<normZ z ∧ (↑(r^2):ℤ) ∣ normZ z ∧ normZ z≤36*(r:ℤ)^2 := by
    simpa only [z,Int.cast_neg,neg_mul,sub_neg_eq_add] using
      first_negative_small_skew hp hq hr pq pr qr po ro na nb nc o ho h
  obtain ⟨positive,hD,upper⟩ := small
  obtain ⟨k,hK⟩ := hD
  push_cast at hK
  have rpos : (0:ℤ)<r := by exact_mod_cast hr.pos
  have r2 : (0:ℤ)<(r:ℤ)^2 := pow_pos rpos _
  have kp : 0<k := by
    by_contra! H
    have nonpositive : normZ z≤0 := by rw [hK]; exact mul_nonpos_of_nonneg_of_nonpos r2.le H
    exact (not_lt_of_ge nonpositive) positive
  have kc : k≤36 := by
    by_contra! H
    have Q := mul_lt_mul_of_pos_left H r2
    nlinarith only [hK,upper,Q]
  have re : z.re=(2+o.eta)*(a^8).re := by
    dsimp only [z]
    generalize a^8=A
    simp [Zsqrtd.re_mul]
    ring
  have im : z.im=(2-o.eta)*(a^8).im := by
    dsimp only [z]
    generalize a^8=A
    simp [Zsqrtd.im_mul]
    ring
  have Nxy : normZ (a^8)=(p:ℤ)^8 := by rw [normZ_pow,na]
  change (a^8).re^2+(a^8).im^2=(p:ℤ)^8 at Nxy
  have EqNorm : normZ z = ((2+o.eta)*(a^8).re)^2+((2-o.eta)*(a^8).im)^2 := by simp only [normZ,re,im]
  have quotient : k=1 ∨ k=9 := by
    rcases etaSign with E|E
    · apply small_skew_quotient hp hr po ro p5 (by omega) (x:=(a^8).im) (y:=(a^8).re) _ _ kp kc
      · linear_combination Nxy
      · rw [E] at EqNorm
        linear_combination hK-EqNorm
    · apply small_skew_quotient hp hr po ro p5 (by omega) Nxy _ kp kc
      rw [E] at EqNorm
      linear_combination hK-EqNorm
  have axis := skew_axis_at_r hr ro R nc zf hK quotient
  have kill8 : P.f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,P.kill]; simp
  have za : P.f z=(o.eta:ZMod (p^2))*P.f (star a)^8 := by
    simp only [z,map_add,map_mul,map_ofNat,map_intCast,star_pow,map_pow,kill8,mul_zero,zero_add]
  have zs : star z=2*star (a^8)+(o.eta:G)*a^8 := by
    ext <;> simp [z,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have zb : P.f (star z)=2*P.f (star a)^8 := by
    simp only [zs,map_add,map_mul,map_ofNat,map_intCast,star_pow,map_pow,kill8,mul_zero,add_zero]
  let L := P.f (star a)^8*P.f (star c)^2
  have Lunit : IsUnit L := (P.other.pow 8).mul ((norm_units hp hr pr nc P.f).2.pow 2)
  have W : P.f (z*star (c^2))=(o.eta:ZMod (p^2))*L := by
    simp only [map_mul,za,star_pow,map_pow,L]
    ring
  have W' : P.f (star (z*star (c^2)))=(2*yp^2)*L := by
    rw [star_mul,star_star,map_mul,zb,ratio_pow P.f hyp 2,star_pow,map_pow]
    unfold L
    ring
  have comparison : PM ((o.eta:ZMod (p^2))*L) ((2*yp^2)*L) := by
    rcases axis with A|A
    · left
      rw [←W,←W']
      exact congrArg P.f A
    · right
      rw [←W,←W']
      simpa only [map_neg] using congrArg P.f A
  have S : (o.eta:ZMod (p^2))^2=(2*yp^2)^2 := by
    rcases pm_cancel Lunit comparison with A|A
    · rw [A]
    · simp only [A,neg_sq]
  have E : (o.eta:ZMod (p^2))^2=1 := sign_sq o.eta o.eta_sq
  have three : (3:ZMod (p^2))=0 := by linear_combination -S+E-4*P1
  have D := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff 3 (p^2)).mp three)
  have L4 : 4≤p^2 := by simpa [pow_two] using Nat.mul_le_mul hp.two_le hp.two_le
  omega

#print axioms first_negative_excluded
end ThreePrimeResidual.EFEExceptional

