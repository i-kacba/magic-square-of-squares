import MagicSquareResearch.ThreePrimeResidualHeight

/-! Uniform exclusion of two of Schwarz's weighted p²qr orbit representatives. -/
namespace ThreePrimeResidual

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

theorem incompatible_heights {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (p4 : p%4=1) (q4 : q%4=1) (corner : q≤p)
    (edgeP : (p:ℤ)^4 ≤ 2*q*(r:ℤ)^2) (edgeR : (r:ℤ)^4 ≤ 2*(p:ℤ)^4*q) : False := by
  have square := mul_self_le_mul_self (show (0:ℤ)≤(p:ℤ)^4 by positivity) edgeP
  have scale := mul_le_mul_of_nonneg_left edgeR (show (0:ℤ)≤4*(q:ℤ)^2 by positivity)
  have both : (p:ℤ)^4*(p:ℤ)^4 ≤ (8*(q:ℤ)^3)*(p:ℤ)^4 := by nlinarith only [square,scale]
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have quartic := le_of_mul_le_mul_right both (pow_pos pos 4)
  have cubic : (q:ℤ)^3≤(p:ℤ)^3 := by gcongr
  have cap : (p:ℤ)*(p:ℤ)^3≤8*(p:ℤ)^3 := by nlinarith only [quartic,cubic]
  have small := le_of_mul_le_mul_right cap (pow_pos pos 3)
  have := hp.two_le
  have := hq.two_le
  omega

/-- The selected matrices with intermediate p at edge 2, balanced q at
corner 0 and balanced r at edge 2 cannot realize the two magic equations.
The Boolean selects the sign of q at edge 2. -/
theorem exclude_ece {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (p4 : p%4=1) (q4 : q%4=1) (rOdd : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) : ¬ ECE t a b c := by
  intro h
  have po : p%2=1 := by omega
  have qo : q%2=1 := by omega
  obtain ⟨P⟩ := component hp po na
  obtain ⟨Q⟩ := component hq qo nb
  obtain ⟨R⟩ := component hr rOdd nc
  have qa := norm_units hq hp pq.symm na Q.f
  have qc := norm_units hq hr qr nc Q.f
  have pb := norm_units hp hq pq nb P.f
  have rb := norm_units hr hq qr.symm nb R.f
  have corner := diff_coords hq qo Q.f (corner_phase t h Q qa.1 qa.2 qc.1 qc.2)
  let : NeZero p := ⟨hp.ne_zero⟩
  have a4 : P.f (a^4)=0 := by rw [map_pow,show 4=2*2 by decide,pow_mul,P.kill]; simp
  have nza := coords_nonzero P.f a4 (by simpa only [star_pow,map_pow] using P.other.pow 4) hp.one_lt
  have cap := corner_height na nza corner
  have eP := diff_coords hp po P.f (p_phase t h P pb.2)
  have eR := diff_coords hr rOdd R.f (r_phase t h R rb.1)
  have nP : normZ (b*(star c)^2)=(q:ℤ)*(r:ℤ)^2 := by rw [normZ_mul,normZ_pow,normZ_star,nb,nc]
  have nR : normZ (a^4*b)=(q:ℤ)*(p:ℤ)^4 := by rw [normZ_mul,normZ_pow,na,nb,mul_comm]
  have nzP := nonzero_square hq (w:=(star c)^2) Q (by simpa only [star_pow,star_star,map_pow] using qc.1.pow 2)
  have nzR := nonzero_square hq (w:=a^4) Q (by simpa only [star_pow,map_pow] using qa.2.pow 4)
  rw [mul_comm b (a^4)] at nzR
  have boundP := edge_height hp po (nP ▸ coprime_norm hp hq hr pq pr 2) nzP eP
  have boundR := edge_height hr rOdd (nR ▸ coprime_norm hr hq hp qr.symm pr.symm 4) nzR eR
  rw [nP] at boundP
  rw [nR] at boundR
  exact incompatible_heights (r:=r) hp hq pq p4 q4 cap (by linarith only [boundP]) (by linarith only [boundR])

#print axioms exclude_ece
end ThreePrimeResidual
