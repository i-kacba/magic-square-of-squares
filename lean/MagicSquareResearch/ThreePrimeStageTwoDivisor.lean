import MagicSquareResearch.ThreePrimeStageTwoQuotient

/-! The two stage-two divisor comparisons are the same balanced-to-extreme pair. -/
namespace ThreePrimeResidual.StageTwo

open Audit Physical

private theorem real_quotient {A L : G} (hne : A≠0) (prim : EFEComposite.Primitive A)
    (real : (A*L).im=0) : star A ∣ L := by
  let h := (A*L).re
  have H : (h:G)=A*L := by ext <;> simp [h,real]
  obtain ⟨z,d⟩ := primitive_norm_dvd_integer prim (h:=h) (H ▸ dvd_mul_right A L)
  have scalar : (↑(normZ A):G)=A*star A := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  refine ⟨(z:G),mul_left_cancel₀ hne ?_⟩
  calc
    A*L = (h:G) := H.symm
    _ = (↑(normZ A):G)*(z:G) := by rw [d,Int.cast_mul]
    _ = A * (star A*(z:G)) := by rw [scalar,mul_assoc]

private theorem omit_two_signs {x y z u : ℤ} (h : Layout x y z u) :
    ∃ e f : ℤ, (e=1 ∨ e= -1) ∧ (f=1 ∨ f= -1) ∧ e*x+f*y+u=0 := by
  obtain ⟨v,w,hx,hy,_,hu⟩ := h
  have H : u=x+y ∨ u=x-y ∨ u= -x+y ∨ u= -x-y := by unfold PM at *; grind
  rcases H with H|H|H|H
  · exact ⟨-1,-1,Or.inr rfl,Or.inr rfl,by rw [H]; ring⟩
  · exact ⟨-1,1,Or.inr rfl,Or.inl rfl,by rw [H]; ring⟩
  · exact ⟨1,-1,Or.inl rfl,Or.inr rfl,by rw [H]; ring⟩
  · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by rw [H]; ring⟩

private theorem smaller_of_axis {q r : ℕ} {c : G} (hr : r.Prime) (ro : r%2=1)
    (nc : normZ c=r)
    (d : (↑(q^2):ℤ) ∣ (c^2).re ∨ (↑(q^2):ℤ) ∣ (c^2).im) : (q:ℤ)^2 < r := by
  obtain ⟨R⟩ := component hr ro nc
  have axes : (c^2).re≠0 ∧ (c^2).im≠0 := by
    simpa using (AuditStageOne.axes_of_factor hr R 1 (by decide) (w:=1) (by simp))
  have small {t : ℤ} (dv : (↑(q^2):ℤ) ∣ t) (nz : t≠0) : (q:ℤ)^4≤t^2 := by
    have H := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr dv)
    simp only [Int.natAbs_natCast] at H
    have H' : (q:ℤ)^2≤|t| := by rw [←Int.natCast_natAbs]; exact_mod_cast H
    nlinarith only [mul_self_le_mul_self (sq_nonneg (q:ℤ)) H',sq_abs t]
  have N : (c^2).re^2+(c^2).im^2=(r:ℤ)^2 := by
    change normZ (c^2)=_
    rw [normZ_pow,nc]
  apply lt_of_mul_lt_mul_left (a:=(q:ℤ)^2+r) _ (by have := positive_prime hr; positivity)
  rcases d with d|d
  · nlinarith only [N,small d axes.1,sq_pos_of_ne_zero axes.2]
  · nlinarith only [N,small d axes.2,sq_pos_of_ne_zero axes.1]

/-- The retained columns (0,1,3) have the q-exception at 0, and the two
r-factors at 1 and 3 are c² and c*star c. The real sum forces the conjugate
of the cancelled common factor to divide the remaining sum. -/
theorem balanced_divisor_height {name : String} {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (columns :
      namedWord name a b c 0=(star a)^4*(b*star b)*(star c)^2 ∧
      namedWord name a b c 1=(star a)^4*(star b)^2*c^2 ∧
      namedWord name a b c 3=(star a)^4*(star b)^2*(c*star c))
    (layout : NamedLayout name a b c) : (q:ℤ)^2 < r := by
  let A := (star a)^8*(star b)^2
  obtain ⟨e,f,_,hf,rel⟩ := omit_two_signs layout
  let L : G := (e:G)*(b^2*(star c)^4) +
    (f:G)*((star b)^2*c^4) + (star b)^2*(c*star c)^2
  have mul_eq : A*L=(e:G)*(namedWord name a b c 0)^2+
      (f:G)*(namedWord name a b c 1)^2+(namedWord name a b c 3)^2 := by
    rw [columns.1,columns.2.1,columns.2.2]
    dsimp [A,L]
    ring
  have real : (A*L).im=0 := by
    rw [mul_eq]
    simpa only [offset,Zsqrtd.im_add,Zsqrtd.im_mul,Zsqrtd.im_intCast,
      Zsqrtd.re_intCast,zero_mul,zero_add,add_zero] using rel
  have na' : normZ (star a)=p := (normZ_star a).trans na
  have nb' : normZ (star b)=q := (normZ_star b).trans nb
  have prim : EFEComposite.Primitive A := prime_pair_primitive hp hq pq po qo na' nb' 8 2
  have hA : A≠0 := by
    apply EFEComposite.nonzero_of_norm_gt
    dsimp [A]
    rw [normZ_mul,normZ_pow,normZ_pow,na',nb']
    have p2 : (2:ℤ)≤p := by exact_mod_cast hp.two_le
    have q2 : (2:ℤ)≤q := by exact_mod_cast hq.two_le
    have B : (2:ℤ)^8*2^2≤(p:ℤ)^8*(q:ℤ)^2 := by gcongr
    norm_num at B
    omega
  obtain ⟨k,hk⟩ := real_quotient hA prim real
  obtain ⟨Q⟩ := component hq qo nb
  have zero : Q.f L=0 := by
    rw [hk]
    simp [A,star_mul,star_pow,map_mul,map_pow,Q.kill]
  have U := norm_units hq hr qr nc Q.f
  have unit : IsUnit (Q.f (star b)^2 * Q.f c^2) := (Q.other.pow 2).mul (U.1.pow 2)
  have Z : (Q.f (star b)^2 * Q.f c^2) *
      ((f:ZMod (q^2))*Q.f c^2+Q.f (star c)^2)=0 := by
    simp only [L,map_add,map_mul,map_pow,map_intCast,Q.kill,zero_mul,mul_zero,zero_add] at zero
    linear_combination zero
  have eq : (f:ZMod (q^2))*Q.f c^2+Q.f (star c)^2=0 := by
    apply unit.mul_right_inj.mp
    simpa only [mul_zero] using Z
  have pm : PM (Q.f (c^2)) (Q.f (star (c^2))) := by
    rcases hf with rfl|rfl
    · right
      simp only [map_pow,star_pow]
      norm_num at eq
      linear_combination eq
    · left
      simp only [map_pow,star_pow]
      norm_num at eq
      linear_combination -eq
  exact smaller_of_axis hr ro nc (diff_coords hq qo Q.f pm)

#print axioms balanced_divisor_height

end ThreePrimeResidual.StageTwo

