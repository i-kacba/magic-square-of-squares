import MagicSquareResearch.ThreePrimeLedgerFloors

/-! A direct exclusion of the unique class using nondefault prime floors. -/
namespace ThreePrimeResidual.AuditFloors
open Audit

private abbrev n2155 := "I2:0000/*001/01*0"
private abbrev w3' (a b c : G) := (star a)^4*b^2*(star c)^2
private abbrev Fit2155 (a b c : G) :=
  Layout (offset (c0 a b c)) (offset (c1 a b c)) (offset (e2 false a b c)) (offset (w3' a b c))

private theorem p_corner_relation {s : ℕ} {a b c : G} (h : Fit2155 a b c)
    (C : Component s a) (uB : IsUnit (C.f (star b))) :
    PM (C.f ((b*(star c)^2)^2)) (C.f (star ((b*(star c)^2)^2))) := by
  let f := C.f
  have n2 : f a^2=0 := C.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (e2 false a b c)=0 := by columns; simp [n2,n6]
  have H := edge_zero (layout_diff h f) zero
  let K := f (star a)^8 * f (star b)^2
  have unit : IsUnit K := (C.other.pow 8).mul (uB.pow 2)
  apply pm_cancel unit
  convert H using 1 <;> dsimp only [K,f] <;> columns <;> simp only [show C.f a^8=0 from n8,mul_zero,sub_zero] <;> ring

private theorem r_corner_relation {s : ℕ} {a b c : G} (h : Fit2155 a b c)
    (C : Component s c) (ub : IsUnit (C.f b)) :
    PM (C.f ((a^4*b)^2)) (C.f (star ((a^4*b)^2))) := by
  let f := C.f
  have n2 : f c^2=0 := C.kill
  have n4 : f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (e2 false a b c)=0 := by columns; simp [n2]
  have H := edge_zero (layout_diff h f) zero
  let K := f (star c)^4 * f b^2
  have unit : IsUnit K := (C.other.pow 4).mul (ub.pow 2)
  apply pm_symm
  apply pm_cancel unit
  have negR {x y : ZMod (s^2)} (hh : PM x (-y)) : PM x y := pm_symm (pm_neg (pm_symm hh))
  apply negR
  convert H using 1 <;> dsimp only [K,f] <;> columns <;> simp only [show C.f c^4=0 from n4,zero_mul,mul_zero,sub_zero,zero_sub] <;> ring

private theorem coprime_norm {s u v : ℕ} (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (su : s≠u) (sv : s≠v) (k : ℕ) : ¬(s:ℤ) ∣ (u:ℤ)*(v:ℤ)^k := by
  have H : ¬s ∣ u*v^k := by
    intro h
    rcases hs.dvd_mul.mp h with h|h
    · exact su ((Nat.dvd_prime hu).mp h |>.resolve_left hs.ne_one)
    · exact sv ((Nat.dvd_prime hv).mp (hs.dvd_of_dvd_pow h) |>.resolve_left hs.ne_one)
  exact_mod_cast H

private theorem nonzero_square {s : ℕ} (hs : s.Prime) {b w : G} (C : Component s b)
    (unit : IsUnit (C.f (star w))) :
    ((b*w)^2).re≠0 ∧ ((b*w)^2).im≠0 := by
  let : NeZero s := ⟨hs.ne_zero⟩
  apply coords_nonzero C.f _ _ hs.one_lt
  · simp [map_pow,map_mul,mul_pow,C.kill]
  · simpa only [star_pow,star_mul,map_pow,map_mul] using (unit.mul C.other).pow 2

private theorem q_axis {q : ℕ} {a b c : G} (h : Fit2155 a b c)
    (Q : Component q b) (uc : IsUnit (Q.f c)) :
    PM (Q.f (a^8)) (Q.f (star (a^8))) := by
  have b4 : Q.f b^4=0 := by rw [show 4=2*2 by decide,pow_mul,Q.kill]; simp
  have z : diff Q.f (c0 a b c)=0 := by columns; simp [Q.kill]
  have H := (corner_zero (layout_diff h Q.f) z).2
  have K : IsUnit (Q.f (star b)^4*Q.f c^4) := (Q.other.pow 4).mul (uc.pow 4)
  have E1 : diff Q.f (c1 a b c) = Q.f (star (a^8))*(Q.f (star b)^4*Q.f c^4) := by
    columns
    simp only [b4,zero_mul,mul_zero,sub_zero]
    ring
  have E3 : -diff Q.f (w3' a b c) = Q.f (a^8)*(Q.f (star b)^4*Q.f c^4) := by
    unfold w3'
    columns
    simp only [b4,zero_mul,mul_zero,zero_sub,neg_neg]
    ring
  have H' : PM (diff Q.f (c1 a b c)) (-diff Q.f (w3' a b c)) :=
    by unfold PM at *; grind
  rw [E1,E3] at H'
  exact pm_symm (pm_cancel K H')

/-- Assuming only the two actual layout equations. The sharpened published axis bound is unnecessary. -/
theorem excluded_2155 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let d := fun j => offset (namedWord n2155 a b c j)
              Layout (d 0) (d 1) (d 2) (d 3)) : False := by
  have h : Fit2155 a b c := by
    dsimp only at layout
    rw [columns_2155] at layout
    exact layout
  have floor := (exceptional_floors hp hq hr pq pr qr p4 r4 na nb nc layout).1
  have po : p%2=1 := by omega
  have qo : q%2=1 := by omega
  have rOdd : r%2=1 := by omega
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr rOdd nc
  have qa := norm_units hq hp pq.symm na Q.f
  have qc := norm_units hq hr qr nc Q.f
  have pb := norm_units hp hq pq nb P.f
  have rb := norm_units hr hq qr.symm nb R.f
  let : NeZero p := ⟨hp.ne_zero⟩
  have eP := diff_coords hp po P.f (p_corner_relation h P pb.2)
  have eR := diff_coords hr rOdd R.f (r_corner_relation h R rb.1)
  have nP : normZ (b*(star c)^2)=(q:ℤ)*(r:ℤ)^2 := by rw [normZ_mul,normZ_pow,normZ_star,nb,nc]
  have nR : normZ (a^4*b)=(q:ℤ)*(p:ℤ)^4 := by rw [normZ_mul,normZ_pow,na,nb,mul_comm]
  have nzP := nonzero_square hq (w:=(star c)^2) Q (by simpa only [star_pow,star_star,map_pow] using qc.1.pow 2)
  have nzR := nonzero_square hq (w:=a^4) Q (by simpa only [star_pow,map_pow] using qa.2.pow 4)
  rw [mul_comm b (a^4)] at nzR
  have boundP := edge_height hp po (nP ▸ coprime_norm hp hq hr pq pr 2) nzP eP
  have boundR := edge_height hr rOdd (nR ▸ coprime_norm hr hq hp qr.symm pr.symm 4) nzR eR
  rw [nP] at boundP
  rw [nR] at boundR
  have Qphase := q_axis h Q qc.1
  have nA : normZ (a^4)=(p:ℤ)^4 := by rw [normZ_pow,na]
  have nz8 : ((a^4)^2).re≠0 ∧ ((a^4)^2).im≠0 := by
    apply coords_nonzero P.f _ _ hp.one_lt
    · simp [map_pow,←pow_mul,show P.f a^8=0 by rw [show 8=2*4 by decide,pow_mul,P.kill]; simp]
    · simpa only [star_pow,map_pow,←pow_mul] using P.other.pow 8
  have nd : ¬(q:ℤ) ∣ normZ (a^4) := by
    rw [nA]
    have hn : ¬q ∣ p^4 := fun d => pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)).symm
    exact_mod_cast hn
  have Qheight := edge_height hq qo nd nz8 (diff_coords hq qo Q.f (by simpa only [←pow_mul] using Qphase))
  rw [nA] at Qheight
  have sq := mul_self_le_mul_self (show (0:ℤ)≤(p:ℤ)^4 by positivity) boundP
  have prod := mul_le_mul_of_nonneg_left boundR (show (0:ℤ)≤4*(q:ℤ)^2 by positivity)
  have PP : (p:ℤ)^4 ≤ 8*(q:ℤ)^3 := by
    apply le_of_mul_le_mul_right (a:=(p:ℤ)^4)
    · nlinarith only [sq,prod]
    · positivity
  have small : (q:ℤ) ≤ 2*p := by
    by_contra! hbig
    have H := pow_lt_pow_left₀ hbig (by positivity) (by decide : 4≠0)
    nlinarith only [H,Qheight,show (0:ℤ)<(p:ℤ)^4 by positivity]
  have cap := (PP.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 3) (by decide : (0:ℤ)≤8)))
  have ub : (p:ℤ)≤64 := by
    apply le_of_mul_le_mul_right (a:=(p:ℤ)^3)
    · nlinarith only [cap]
    · positivity
  omega

open AuditCone

theorem outstanding_after_2155 : (ledger.filter fun t =>
    t.key != 389 && t.key != 471 && t.key != 2155).length = 114 := by decide +kernel

/-- Only the strict inequalities for the other 114 ledger rows remain as premises. -/
theorem catalogue_of_strict_terms {k : ℕ} {label : String} (listed : (k,label)∈catalogue)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (physical : let d := fun j => offset (namedWord label a b c j)
                Layout (d 0) (d 1) (d 2) (d 3))
    (bounds : ∀ t∈ledger, t.key=k → k≠389 → k≠471 → k≠2155 →
      ∀ b∈t.terms, Meets (![ (p:ℚ),(q:ℚ),(r:ℚ)] : Fin 3 → ℚ) b) :
    k ∈ AuditCone.residual := by
  apply signed_catalogue_reduction listed hp hq hr pq pr qr po qo ro na nb nc physical
  intro t member eqk k0 k1
  refine ⟨ledger_floors listed hp hq hr pq pr qr po qo ro na nb nc physical member eqk,?_⟩
  apply bounds t member eqk k0 k1
  intro key
  have name_test : catalogue.all (fun e => decide (e.1=2155 → e.2=n2155)) = true := by decide +kernel
  have ln : label=n2155 := (of_decide_eq_true (List.all_eq_true.mp name_test (k,label) listed)) key
  rw [ln] at physical
  exact excluded_2155 hp hq hr pq pr qr po qo ro na nb nc physical

#print axioms excluded_2155
#print axioms outstanding_after_2155
#print axioms catalogue_of_strict_terms
end ThreePrimeResidual.AuditFloors
