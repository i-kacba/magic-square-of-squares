import MagicSquareResearch.ThreePrimeResidualEFC

/-! Local Gaussian reductions for Schwarz's complementary-axis EEE form. -/
namespace ThreePrimeResidual.AuditLast
open MagicSquareCenter

def w0 (a b c : G) := (star a)^4*(star b)^2*(star c)^2
def w1 (a b c : G) := (star a)^4*b^2*c^2
def w2 (a b c : G) := a*(star a)^3*(b*star b)*c^2
def w3 (a b c : G) := (star a)^4*(star b)^2*(c*star c)
def Fits (a b c : G) :=
  Layout (offset (w0 a b c)) (offset (w1 a b c)) (offset (w2 a b c)) (offset (w3 a b c))

macro "last_expand" : tactic => `(tactic|
  simp only [diff,w0,w1,w2,w3,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

private theorem p_phase {p : ℕ} {a b c : G} (P : Component p a) (h : Fits a b c) :
    PM (P.f ((b*c)^4)) (P.f (star ((b*c)^4))) := by
  let f := P.f
  have n2 : f a^2=0 := P.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (w2 a b c)=0 := by last_expand; simp [n2,n6]
  have H := pm_symm (edge_zero (layout_diff h f) zero)
  apply pm_cancel (P.other.pow 8)
  convert H using 1 <;> (try last_expand) <;> simp [n8] <;> ring

theorem weak_height {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1)
    {a b c : G} (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (P : Component p a) (Q : Component q b) (h : Fits a b c) :
    (p:ℤ)^4 ≤ 2*(q:ℤ)^2*(r:ℤ)^2 := by
  let w := (b*c)^2
  have nrm : normZ w=((q:ℤ)*(r:ℤ))^2 := by rw [normZ_pow,normZ_mul,nb,nc]
  have nd : ¬(p:ℤ) ∣ normZ w := by
    rw [nrm]
    have free : ¬p ∣ (q*r)^2 := fun z => by
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow z) with d|d
      · exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
      · exact pr ((Nat.prime_dvd_prime_iff_eq hp hr).mp d)
    exact_mod_cast free
  let : NeZero q := ⟨hq.ne_zero⟩
  have kb : Q.f b^4=0 := by rw [show 4=2*2 by decide,pow_mul,Q.kill]; simp
  have zero : Q.f (w^2)=0 := by simp [w,map_pow,map_mul,mul_pow,←pow_mul,kb]
  have unit := (Q.other.mul (norm_units hq hr qr nc Q.f).2).pow 4
  have u : IsUnit (Q.f (star (w^2))) := by simpa [w,star_pow,star_mul,map_pow,map_mul,←pow_mul,mul_comm] using unit
  have nz := coords_nonzero Q.f zero u hq.one_lt
  have phase := p_phase P h
  have H := edge_height hp po nd nz (diff_coords hp po P.f (w:=w^2) (by simpa only [w,←pow_mul] using phase))
  rw [nrm] at H
  nlinarith only [H]

private theorem orientations {a b c d : ℤ} (h : Layout a b c d) :
    (PM c (a+b) ∧ PM d (a-b)) ∨ (PM c (a-b) ∧ PM d (a+b)) := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  unfold PM at *
  grind

private theorem fromPlus {n : ℕ} (f : G →+* ZMod (n^2)) {x y z : G}
    (h : PM (offset z) (offset x+offset y)) (zero : diff f z=0) :
    diff f x= -(diff f y) := by
  simp only [diff_eq] at zero ⊢
  rcases h with h|h <;> rw [h] at zero <;> push_cast at zero
  · linear_combination zero
  · linear_combination -zero

private theorem fromMinus {n : ℕ} (f : G →+* ZMod (n^2)) {x y z : G}
    (h : PM (offset z) (offset x-offset y)) (zero : diff f z=0) :
    diff f x=diff f y := by
  simp only [diff_eq] at zero ⊢
  rcases h with h|h <;> rw [h] at zero <;> push_cast at zero
  · linear_combination zero
  · linear_combination -zero

private theorem reduceCorners {n : ℕ} (f : G →+* ZMod (n^2)) (a b c : G)
    (kill : f b^4=0 ∨ f c^4=0) (ub : IsUnit (f (star b))) (uc : IsUnit (f (star c))) :
    (diff f (w0 a b c)= -(diff f (w1 a b c)) → f (a^8)=f (star (a^8))) ∧
    (diff f (w0 a b c)=diff f (w1 a b c) → f (a^8)= -f (star (a^8))) := by
  let K := f (star b)^4*f (star c)^4
  have U : IsUnit K := (ub.pow 4).mul (uc.pow 4)
  have e0 : diff f (w0 a b c) = f (star a)^8*K := by
    rcases kill with h|h <;> last_expand <;> simp [K,h] <;> ring
  have e1 : diff f (w1 a b c) = -(f a^8*K) := by
    rcases kill with h|h <;> last_expand <;> simp [K,h] <;> ring
  rw [e0,e1,neg_neg,star_pow,map_pow,map_pow]
  constructor <;> intro H <;> apply U.mul_left_inj.mp
  · exact H.symm
  · linear_combination H

private theorem axis_coordinates {s : ℕ} (hs : s.Prime) (so : s%2=1)
    (f : G →+* ZMod (s^2)) (z : G) :
    (f z=f (star z) → (s:ℤ)^2 ∣ z.im) ∧
    (f z= -f (star z) → (s:ℤ)^2 ∣ z.re) := by
  have two : IsUnit (2 : ZMod (s^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hs (d:=2) (a:=2) (by decide)).2
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := hs.two_le
    omega
  let I : G := ⟨0,1⟩
  have ii : I*(-I)=1 := by decide
  have fi := IsUnit.of_mul_eq_one (f (-I)) (by simpa only [map_mul,map_one] using congrArg f ii)
  have re : z+star z=(2:G)*(z.re:ℤ) := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have im : z-star z=(2:G)*I*(z.im:ℤ) := by ext <;> simp [I,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  constructor <;> intro h
  · have H := congrArg f im
    simp only [map_sub,map_mul,map_ofNat,map_intCast,h,sub_self] at H
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((two.mul fi).mul_right_inj.mp (by simpa using H.symm))
  · have H := congrArg f re
    simp only [map_add,map_mul,map_ofNat,map_intCast,h,neg_add_cancel] at H
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (two.mul_right_inj.mp (by simpa using H.symm))

theorem complementary {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (qr : q≠r)
    (qo : q%2=1) (ro : r%2=1) {a b c : G}
    (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) (Q : Component q b) (R : Component r c)
    (h : Fits a b c) :
    ((q:ℤ)^2 ∣ (a^8).im ∧ (r:ℤ)^2 ∣ (a^8).re) ∨
    ((r:ℤ)^2 ∣ (a^8).im ∧ (q:ℤ)^2 ∣ (a^8).re) := by
  have q4 : Q.f b^4=0 := by rw [show 4=2*2 by decide,pow_mul,Q.kill]; simp
  have r4 : R.f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,R.kill]; simp
  have qz : diff Q.f (w2 a b c)=0 := by last_expand; simp [Q.kill]
  have rz : diff R.f (w3 a b c)=0 := by last_expand; simp [R.kill]
  have CQ := reduceCorners Q.f a b c (Or.inl q4) Q.other (norm_units hq hr qr nc Q.f).2
  have CR := reduceCorners R.f a b c (Or.inr r4) (norm_units hr hq qr.symm nb R.f).2 R.other
  have Qx := axis_coordinates hq qo Q.f (a^8)
  have Rx := axis_coordinates hr ro R.f (a^8)
  rcases orientations h with ⟨plus,minus⟩|⟨minus,plus⟩
  · exact Or.inl ⟨Qx.1 (CQ.1 (fromPlus Q.f plus qz)),Rx.2 (CR.2 (fromMinus R.f minus rz))⟩
  · exact Or.inr ⟨Rx.1 (CR.1 (fromPlus R.f plus rz)),Qx.2 (CQ.2 (fromMinus Q.f minus qz))⟩

#print axioms weak_height
#print axioms complementary
end ThreePrimeResidual.AuditLast
