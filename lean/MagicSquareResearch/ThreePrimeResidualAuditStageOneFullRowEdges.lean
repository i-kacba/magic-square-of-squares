import MagicSquareResearch.ThreePrimeResidualAuditStageOneFullRowNamed
import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Edge heights of the named CFE and EFC stage-one rows. -/
namespace ThreePrimeResidual.Physical

open Audit AuditStageOne

private theorem not_dvd_pow_other {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (ne : s≠t) (k : ℕ) :
    ¬ (s:ℤ) ∣ (t:ℤ)^k := by
  intro h
  have H : s ∣ t^k := by exact_mod_cast h
  exact ne ((Nat.prime_dvd_prime_iff_eq hs ht).mp (hs.dvd_of_dvd_pow H))

private theorem kill_square {s : ℕ} {a : G} (P : Component s a) {n : ℕ} (hn : 0 < n) :
    (P.f a ^ n)^2 = 0 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,P.kill,zero_pow hn.ne']

/-- The two CFE corner orientations leave a factor of norm p or p³. -/
theorem cfe_edge {name : String} (t : Bool)
    (p0 : namedWeights name 0 0= -1) (p1 : namedWeights name 0 1= -2)
    (q0 : namedWeights name 1 0= -1) (q1 : namedWeights name 1 1=(if t then 1 else -1))
    (r0 : namedWeights name 2 0= -1) (r1 : namedWeights name 2 1=(if t then 1 else -1))
    (r2 : namedWeights name 2 2=0)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (qr : q≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord name a b c
      Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    (r:ℤ)^4 < 2*(p:ℤ)^3 := by
  obtain ⟨R⟩ := component hr ro nc
  let z := if t then star a else a
  let n : ℕ := if t then 3 else 1
  let X := z^n
  let K := (if t then a else (star a)^3)*(star b)^2*(star c)^2
  have orient0 : namedWord name a b c 0=K*X ∨ star (namedWord name a b c 0)=K*X := by
    left
    cases t <;> norm_num [K,X,z,n,namedWord,p0,q0,r0,factor,Int.toNat] <;> ring
  have orient1 : namedWord name a b c 1=K*star X ∨ star (namedWord name a b c 1)=K*star X := by
    cases t
    · left
      norm_num [K,X,z,n,namedWord,p1,q1,r1,factor,Int.toNat] <;> ring
    · right
      norm_num [K,X,z,n,namedWord,p1,q1,r1,factor,Int.toNat,star_mul,star_pow] <;> ring
  have zero : diff R.f (namedWord name a b c 2)=0 := by
    norm_num [namedWord,r2,factor,Int.toNat,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,R.kill]
  have kill : R.f (star K)^2=0 := by
    cases t <;> simp [K,star_mul,star_pow,map_mul,map_pow,mul_pow,kill_square R (by decide : 0 < 2)]
  have Pa := norm_units hr hp pr.symm na R.f
  have Pb := norm_units hr hq qr.symm nb R.f
  have unit : IsUnit (R.f K) := by
    cases t
    · simpa [K] using ((Pa.2.pow 3).mul (Pb.2.pow 2)).mul (R.other.pow 2)
    · simpa [K] using (Pa.1.mul (Pb.2.pow 2)).mul (R.other.pow 2)
  have nz : normZ z=p := by cases t <;> simp [z,normZ_star,na]
  have npos : 0 < n := by cases t <;> decide
  obtain ⟨P⟩ := component hp po nz
  have axes : (X^2).re≠0 ∧ (X^2).im≠0 := by
    simpa [X] using axes_of_factor hp (w:=1) P n npos (by simp)
  have N : normZ X=(p:ℤ)^n := by simp [X,normZ_pow,nz]
  have free : ¬(r:ℤ)∣normZ X := by rw [N]; exact not_dvd_pow_other hr hp pr.symm n
  have bound := edge_bound hr ro R.f layout orient0 orient1 (Or.inl zero) kill unit free axes
  rw [N] at bound
  cases t
  · have hp1 : (1:ℤ)≤p := by exact_mod_cast hp.one_lt.le
    have H := pow_le_pow_right₀ hp1 (show (1:ℕ)≤3 by decide)
    norm_num [n] at bound H
    linarith only [bound,H]
  · simpa [n] using bound

/-- All EFC rows here leave the lower corner generator as the reduced
factor at the exceptional p edge. -/
theorem efc_edge {name : String}
    (p0 : namedWeights name 0 0= -2) (p1 : namedWeights name 0 1= -2)
    (p2 : namedWeights name 0 2= -1)
    (q0 : namedWeights name 1 0= -1) (q1 : namedWeights name 1 1= -1)
    (r0 : namedWeights name 2 0=0) (r1 : namedWeights name 2 1= -1)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (po : p%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord name a b c
      Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) :
    (p:ℤ)^4 < 2*(r:ℤ) := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨R⟩ := component hr ro nc
  let K := (star a)^4*(star b)^2*star c
  have orient0 : namedWord name a b c 0=K*c ∨ star (namedWord name a b c 0)=K*c := by
    left
    norm_num [K,namedWord,p0,q0,r0,factor,Int.toNat] <;> ring
  have orient1 : namedWord name a b c 1=K*star c ∨ star (namedWord name a b c 1)=K*star c := by
    left
    norm_num [K,namedWord,p1,q1,r1,factor,Int.toNat] <;> ring
  have zero : diff P.f (namedWord name a b c 2)=0 := by
    norm_num [namedWord,p2,factor,Int.toNat,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
      P.kill,kill_square P (by decide : 0 < 3)]
  have kill : P.f (star K)^2=0 := by
    simp [K,star_mul,star_pow,map_mul,map_pow,mul_pow,kill_square P (by decide : 0 < 4)]
  have unit : IsUnit (P.f K) := by
    simpa [K] using ((P.other.pow 4).mul ((norm_units hp hq pq nb P.f).2.pow 2)).mul
      (norm_units hp hr pr nc P.f).2
  have axes : (c^2).re≠0 ∧ (c^2).im≠0 := by
    simpa using axes_of_factor hr (w:=1) R 1 (by decide) (by simp)
  have free : ¬(p:ℤ)∣normZ c := by
    rw [nc]
    intro h
    exact pr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (by exact_mod_cast h))
  have bound := edge_bound hp po P.f layout orient0 orient1 (Or.inl zero) kill unit free axes
  rwa [nc] at bound

#print axioms cfe_edge
#print axioms efc_edge
end ThreePrimeResidual.Physical
