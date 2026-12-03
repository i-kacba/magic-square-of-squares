import MagicSquareResearch.ThreePrimeSharedCornerBalancedLocal

/-! Elimination of the normalized one-change and two-change patterns. -/
namespace ThreePrimeResidual.SharedCornerBalanced

open MagicSquareCenter
open SharedEdge (Skew)

def side (z : G) (s : Bool) : G := if s then z else star z

theorem norm_side (z : G) (b : Bool) : normZ (side z b)=normZ z := by
  cases b <;> simp [side,normZ_star]

theorem fit_conj {W V : G} {x y : ℤ} {i : Fin 4} (h : Fits W x y i)
    (e : star W=V) : Fits V x y i := by
  rw [←e]
  simpa [Fits,offset,←star_pow,Zsqrtd.im_star] using h

/-- If only one depth-two choice changes between the two extreme columns,
the balanced column matches one of them after orientation at that prime. -/
theorem one_flip {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (r4 : r%4=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {x y : ℤ} {s t u v : Fin 4} (sc : s.val<2) (ts : t≠s) (us : u≠s) (vs : v≠s)
    (ut : u≠t) (vt : v≠t) (uv : u≠v)
    (dp : (↑(p^2):ℤ)∣directions x y s) (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Fv : Fits (((star P)^4*Q^4)*R^2) x y v)
    {b c : Bool} (Ft : Fits (((side P b)^4*(side Q c)^4)*((r:ℤ):G)) x y t) : False := by
  have ro : r%2=1 := by omega
  have aligned : ∃ a : Bool, Fits ((P^4*(side Q a)^4)*((r:ℤ):G)) x y t := by
    cases b
    · refine ⟨!c,fit_conj Ft ?_⟩
      cases c <;> simp [side,star_mul,star_pow] <;> ring
    · exact ⟨c,by simpa [side] using Ft⟩
  obtain ⟨a,FA⟩ := aligned
  have small : (p:ℤ)^4≤2*(r:ℤ) := by
    cases a
    · have FV : Fits ((P^4*(star Q)^4)*(star R)^2) x y v := by
        apply fit_conj Fv
        simp only [star_mul,star_pow,star_star]
        ring
      exact balanced_comparison hp hq hr pq pr po ro NP ((normZ_star Q).trans NQ)
        ((normZ_star R).trans NR) sc ts vs dp FV (by simpa [side] using FA)
    · exact balanced_comparison hp hq hr pq pr po ro NP NQ NR sc ts us dp Fu
        (by simpa [side] using FA)
  have UR (f : G →+* ZMod (r^2)) : IsUnit (f (Q^4)) := by
    rw [map_pow]
    exact ((norm_units hr hq qr.symm NQ f).1.pow 4)
  obtain ⟨f,E⟩ := balanced_modulus hr ro (Z:=P) (s:=s) NR UR sc us vs ut vt uv dr
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using Fu)
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using Fv)
  have axes := prime_axes hp po NP (by decide : 0<8)
  apply single_flip_bounds_false hp small
  by_cases tc : t.val<2
  · rw [if_pos tc] at E
    exact Or.inl (by simpa only [NP] using pure_bound hr ro (norm_free hr hp pr.symm NP) axes f E)
  · rw [if_neg tc] at E
    have odd : Odd (normZ P) := by rw [NP]; exact_mod_cast Nat.odd_iff.mpr po
    exact Or.inr (by simpa only [NP] using skew_bound hr r4 odd axes f E)

/-- Both depth-two changes force the balanced index onto an edge, together
with strict bounds on the simple prime relative to the product. -/
theorem two_flips {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (r4 : r%4=1)
    {P Q R : G} (NP : normZ P=p) (NQ : normZ Q=q) (NR : normZ R=r)
    {x y : ℤ} {s t u v : Fin 4} (sc : s.val<2) (us : u≠s) (vs : v≠s)
    (ut : u≠t) (vt : v≠t) (uv : u≠v)
    (dp : (↑(p^2):ℤ)∣directions x y s) (dq : (↑(q^2):ℤ)∣directions x y s)
    (dr : (↑(r^2):ℤ)∣directions x y t)
    (Fu : Fits ((P^4*Q^4)*R^2) x y u) (Fv : Fits (((star P)^4*(star Q)^4)*R^2) x y v) :
    2 ≤ t.val ∧ 2*((p:ℤ)*(q:ℤ))^4<(r:ℤ)^4 ∧ 6*(r:ℤ)^2<((p:ℤ)*(q:ℤ))^8 := by
  have ro : r%2=1 := by omega
  have FV : Fits ((P^4*Q^4)*(star R)^2) x y v := by
    apply fit_conj Fv
    simp only [star_mul,star_pow,star_star]
    ring
  have D := joint_coordinate hp hq pq po qo NP NQ sc us vs dp dq Fu FV
  have lo : 2*((p:ℤ)*(q:ℤ))^4<(r:ℤ)^4 := by
    simpa only [Nat.cast_mul] using opposite_height (Nat.mul_pos hp.pos hq.pos) NR
      (prime_axes hr ro NR (by decide : 0<4)) D
  have N : normZ (P*Q)=(p:ℤ)*(q:ℤ) := by rw [normZ_mul,NP,NQ]
  have np : EFEComposite.Primitive P := by simpa using FullPrime.primitive_gaussian_power hp po NP 1
  have nq : EFEComposite.Primitive Q := by simpa using FullPrime.primitive_gaussian_power hq qo NQ 1
  have prim : EFEComposite.Primitive (P*Q) := EFEComposite.primitive_mul np nq
    (by simpa only [NP,NQ,Int.natAbs_natCast] using (Nat.coprime_primes hp hq).mpr pq)
  have oddP : Odd (p:ℤ) := by exact_mod_cast Nat.odd_iff.mpr po
  have oddQ : Odd (q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr qo
  have odd : Odd (normZ (P*Q)) := N ▸ oddP.mul oddQ
  have gt : 1<normZ (P*Q) := by
    have h : 1<p*q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
    rw [N]
    exact_mod_cast h
  have axes := EFEComposite.pow_off_axes prim odd gt (by decide : 0<8)
  have free : ¬(r:ℤ)∣normZ (P*Q) := by
    rw [normZ_mul]
    intro h
    exact ((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp h).elim
      (norm_free hr hp pr.symm NP) (norm_free hr hq qr.symm NQ)
  obtain ⟨f,E⟩ := balanced_modulus hr ro (Z:=P*Q) (H:=1) NR
    (by intro f; simp) sc us vs ut vt uv dr
    (by simpa only [mul_one,mul_pow,mul_assoc,mul_comm,mul_left_comm] using Fu)
    (by simpa only [mul_one,mul_pow,star_mul,mul_assoc,mul_comm,mul_left_comm] using Fv)
  by_cases tc : t.val<2
  · rw [if_pos tc] at E
    have hi := pure_bound hr ro free axes f E
    rw [N] at hi
    exact (not_lt_of_ge hi lo).elim
  · rw [if_neg tc] at E
    exact ⟨by omega,lo,by simpa only [N] using skew_bound hr r4 odd axes f E⟩

#print axioms one_flip
#print axioms two_flips
end ThreePrimeResidual.SharedCornerBalanced

