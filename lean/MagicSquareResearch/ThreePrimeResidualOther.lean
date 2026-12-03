import MagicSquareResearch.ThreePrimeResidualOtherPhase
import MagicSquareResearch.ThreePrimeResidualHeight

/-! Uniform height bounds at the three center primes for the opposite-edge ECE cases. -/
namespace ThreePrimeResidual.Other

/-- The nonzero-coordinate condition follows at the prime u dividing z.
The two primes in the norm exclude s as a common coordinate divisor. -/
private theorem mixed_height {s u v : ℕ} (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (su : s≠u) (sv : s≠v) (odd : s%2=1) (k : ℕ) {z w : G}
    (nz : normZ z=(u:ℤ)) (nw : normZ w=(v:ℤ)^k)
    (U : Component u z) (uW : IsUnit (U.f (star w))) (f : G →+* ZMod (s^2))
    (localEq : PM (f ((z*w)^2)) (f (star ((z*w)^2)))) :
    (s:ℤ)^4 ≤ 2*(u:ℤ)*(v:ℤ)^k := by
  let : NeZero u := ⟨hu.ne_zero⟩
  have nrm : normZ (z*w)=(u:ℤ)*(v:ℤ)^k := by rw [normZ_mul,nz,nw]
  have free : ¬s ∣ u*v^k := by
    intro h
    rcases hs.dvd_mul.mp h with h|h
    · exact su ((Nat.dvd_prime hu).mp h |>.resolve_left hs.ne_one)
    · exact sv ((Nat.dvd_prime hv).mp (hs.dvd_of_dvd_pow h) |>.resolve_left hs.ne_one)
  have nondiv : ¬(s:ℤ) ∣ normZ (z*w) := by rw [nrm]; exact_mod_cast free
  have nzCoords : ((z*w)^2).re≠0 ∧ ((z*w)^2).im≠0 := by
    apply coords_nonzero U.f _ _ hu.one_lt
    · simp [map_pow,map_mul,mul_pow,U.kill]
    · simpa only [star_pow,star_mul,map_pow,map_mul] using (uW.mul U.other).pow 2
  have bound := edge_height hs odd nondiv nzCoords (diff_coords hs odd f localEq)
  rwa [nrm,←mul_assoc] at bound

/-- Each inequality follows from the actual layout. The exponent in the
middle inequality is two for *001/010*, one for *011/011*. -/
theorem necessary_heights {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) (h : Realizes t a b c) :
    (p:ℤ)^4 ≤ 2*(q:ℤ)*(r:ℤ)^2 ∧
    (q:ℤ)^4 ≤ 2*(p:ℤ)*(r:ℤ)^(if t then 1 else 2 : ℕ) ∧
    (r:ℤ)^4 ≤ 2*(q:ℤ)*(p:ℤ)^4 := by
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr ro nc
  have qa := norm_units hq hp pq.symm na Q.f
  have qc := norm_units hq hr qr nc Q.f
  have pb := norm_units hp hq pq nb P.f
  have pc := norm_units hp hr pr nc P.f
  have rb := norm_units hr hq qr.symm nb R.f
  have Pphase := p_phase t h P pb.2
  have Qphase := corner_phase t h Q qa.1 qa.2 qc.2
  have Rphase := r_phase t h R rb.1
  refine ⟨mixed_height hp hq hr pq pr po 2 nb (w:=(star c)^2)
      (by rw [normZ_pow,normZ_star,nc]) Q
      (by simpa only [star_pow,star_star,map_pow] using qc.1.pow 2) P.f Pphase,?_,?_⟩
  · apply mixed_height hq hp hr pq.symm qr qo _ na (w:=if t then c else (star c)^2) _ P _ Q.f Qphase
    · cases t <;> simp [normZ_pow,normZ_star,nc]
    · cases t <;> simp [star_pow,map_pow,pc.2,pc.1.pow 2]
  · apply mixed_height hr hq hp qr.symm pr.symm ro 4 nb (w:=a^4) (by rw [normZ_pow,na]) Q _ R.f
    · simpa only [mul_comm b (a^4)] using Rphase
    · simpa only [star_pow,map_pow] using qa.2.pow 4

/-- The three simultaneous heights imply max(p,q) ≤ 8. -/
theorem max_le_eight {p q r : ℕ} (hp : 0<p) (ep : (p:ℤ)^4≤2*q*(r:ℤ)^2)
    (eq : (q:ℤ)^4≤2*p*(r:ℤ)^2) (er : (r:ℤ)^4≤2*q*(p:ℤ)^4) :
    max p q ≤ 8 := by
  let M : ℤ := (max p q : ℕ)
  have P : (p:ℤ)≤M := by dsimp [M]; exact_mod_cast le_max_left p q
  have Q : (q:ℤ)≤M := by dsimp [M]; exact_mod_cast le_max_right p q
  have pos : 0<M := lt_of_lt_of_le (by exact_mod_cast hp) P
  have eM : M^4≤2*M*(r:ℤ)^2 := by
    rcases le_total p q with h|h
    · have value : M=(q:ℤ) := by dsimp [M]; exact_mod_cast max_eq_right h
      rw [value]
      exact eq.trans (by gcongr)
    · have value : M=(p:ℤ) := by dsimp [M]; exact_mod_cast max_eq_left h
      rw [value]
      exact ep.trans (by gcongr)
  have rM : (r:ℤ)^4≤2*M*M^4 := er.trans (by gcongr)
  have square := mul_self_le_mul_self (show (0:ℤ)≤M^4 by positivity) eM
  have scale := mul_le_mul_of_nonneg_left rM (show (0:ℤ)≤4*M^2 by positivity)
  have H : M*M^7≤8*M^7 := by nlinarith only [square,scale]
  have cap := le_of_mul_le_mul_right H (pow_pos pos 7)
  dsimp only [M] at cap
  exact_mod_cast cap

theorem excluded {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (q4 : q%4=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) : ¬ Realizes t a b c := by
  intro h
  obtain ⟨ep,eq,er⟩ := necessary_heights hp hq hr pq pr qr (by omega) (by omega) ro na nb nc t h
  have eq' : (q:ℤ)^4≤2*p*(r:ℤ)^2 := by
    cases t
    · exact eq
    · simp at eq
      have R : (1:ℤ)≤r := by exact_mod_cast hr.one_lt.le
      exact eq.trans (by gcongr; nlinarith)
  have cap := max_le_eight hp.pos ep eq' er
  have := le_max_left p q
  have := le_max_right p q
  have := hp.two_le
  have := hq.two_le
  omega

#print axioms necessary_heights
#print axioms max_le_eight
#print axioms excluded
end ThreePrimeResidual.Other
