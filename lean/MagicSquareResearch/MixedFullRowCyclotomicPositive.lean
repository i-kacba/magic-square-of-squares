import MagicSquareResearch.MixedFullRowCyclotomicPrime

/-! The sign test is the positive real-trace branch for the same physical words. -/
namespace MagicSquareCenter.MixedFullRow
open ThreePrimeResidual SquarefreeDoublePair

private theorem product_trace {U V X Y : G} {N : ℤ} (nz : N≠0)
    (u : normZ U=N) (v : normZ V=N) (x : normZ X=N)
    (rel : Y*V^2=star X*(star U)^2) :
    N*(X*Y).re=2*(U*V).re^2-N^2 := by
  have zz (z : G) : z*star z=(normZ z:G) := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have z : (N:G)≠0 := by exact_mod_cast nz
  have H : (N:G)*(X*Y)=star (U*V)^2 := by
    apply mul_right_cancel₀ z
    calc _ = X*(star V)^2*(Y*V^2) := by rw [←v,←zz]; ring
         _ = (X*star X)*(star (U*V))^2 := by rw [rel,star_mul]; ring
         _ = _ := by rw [zz,x,mul_comm]
  have M : normZ (U*V)=N^2 := by rw [normZ_mul,u,v,pow_two]
  change (U*V).re^2+(U*V).im^2=N^2 at M
  have rr : (star (U*V)^2).re=(U*V).re^2-(U*V).im^2 := by
    rw [pow_two,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star]
    ring
  calc N*(X*Y).re=(star (U*V)^2).re := by
         simpa only [Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,mul_zero,add_zero] using congrArg Zsqrtd.re H
       _ = _ := by rw [rr]; linear_combination -M

variable {ι : Type*} [Fintype ι]

/-- With N equal to the squared Gaussian norm scale, the two real parts
are s=Re(XY)/N and r=Re(UV)/N. The displayed equality is exactly s=2r²−1. -/
theorem positive_iff (A : ι → G) (tag : ι → Fin 4) (sign : Fin 4 → Bool) (lo hi : Bool)
    (odd : Odd ((∏ i, normZ (A i))^4)) :
    let N := (∏ i, normZ (A i))^4
    let B := cell A tag sign
    N*(B (light lo)*B (light (!lo))).re=2*(B (heavy hi)*B (heavy (!hi))).re^2-N^2 ↔
      sign (light lo)=sign (light (!lo)) := by
  let w := cell A tag (fun _ => true)
  let N := (∏ i, normZ (A i))^4
  have nz : N≠0 := by obtain ⟨k,E⟩ := odd; change N=2*k+1 at E; omega
  have H := product_trace nz (cell_norm A tag (fun _ => true) (heavy hi))
    (cell_norm A tag (fun _ => true) (heavy (!hi))) (cell_norm A tag (fun _ => true) (light lo))
    (unsigned_relation A tag lo hi)
  change N*(w (light lo)*w (light (!lo))).re=2*(w (heavy hi)*w (heavy (!hi))).re^2-N^2 at H
  have nonzero : 2*(w (heavy hi)*w (heavy (!hi))).re^2-N^2≠0 := by
    have O : Odd (N^2) := odd.pow
    obtain ⟨k,E⟩ := O
    omega
  have pick j : cell A tag sign j=if sign j then w j else -w j := by rfl
  dsimp only
  change N*(cell A tag sign (light lo)*cell A tag sign (light (!lo))).re=2*(cell A tag sign (heavy hi)*cell A tag sign (heavy (!hi))).re^2-N^2 ↔ _
  rw [pick,pick,pick,pick]
  generalize ex : sign (light lo)=sx
  generalize ey : sign (light (!lo))=sy
  generalize eu : sign (heavy hi)=su
  generalize ev : sign (heavy (!hi))=sv
  cases sx <;> cases sy <;> cases su <;> cases sv <;>
    simp [-Zsqrtd.re_mul,mul_neg,neg_mul,H] <;> omega

/-- Two distinct divisors of the squarefree center, on the positive branch
of a physically oriented mixed layout. The trace is explicitly reduced. -/
theorem positive_primes {e : ℕ} (A : e.primeFactors → G) (tag : e.primeFactors → Fin 4)
    (onto : Function.Surjective tag) (norm : ∀ i, normZ (A i)=(i:ℕ))
    (split : ∀ i : e.primeFactors, (i:ℕ)%4=1)
    (sign : Fin 4 → Bool) (lo hi : Bool)
    (sum : (cell A tag sign (heavy (!hi))).im=(cell A tag sign (heavy hi)).im+(cell A tag sign (light lo)).im)
    (diff : (cell A tag sign (light (!lo))).im=(cell A tag sign (heavy hi)).im-(cell A tag sign (light lo)).im)
    (positive : let B := cell A tag sign
                let N := normZ (B (heavy hi))
                N*(B (light lo)*B (light (!lo))).re=2*(B (heavy hi)*B (heavy (!hi))).re^2-N^2) :
    let B := cell A tag sign
    let r : ℚ := ((B (heavy hi)*B (heavy (!hi))).re:ℚ)/(normZ (B (heavy hi)):ℚ)
    ∃ i j : e.primeFactors, i≠j ∧ ((i:ℕ):ℤ)^4 ∣ mixedLeftCubic r.num r.den ∧
      ((j:ℕ):ℤ)^4 ∣ mixedRightCubic r.num r.den ∧ ((i:ℕ)%7=1 ∨ (i:ℕ)%7=6) := by
  let B := cell A tag sign
  let N := normZ (B (heavy hi))
  let v := (B (heavy hi)*B (heavy (!hi))).re
  let r : ℚ := (v:ℚ)/(N:ℚ)
  have odd : Odd (∏ i, normZ (A i)) := by
    apply Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by exact odd_one)
    intro i _
    rw [norm i]
    exact StageTwo.odd_prime (by have := split i; omega)
  have nonzero : (∏ i, normZ (A i))≠0 := by obtain ⟨k,E⟩ := odd; omega
  have pos := (positive_iff A tag sign lo hi odd.pow).mp (by rwa [←cell_norm A tag sign (heavy hi)])
  have nne : N≠0 := by change normZ (cell A tag sign (heavy hi))≠0; rw [cell_norm]; exact pow_ne_zero 4 nonzero
  have Q : (r.num:ℚ)/(r.den:ℚ)=(v:ℚ)/(N:ℚ) := r.num_div_den
  have rat : r.num*N=(r.den:ℤ)*v := by
    have H := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero) (by exact_mod_cast nne)).mp Q
    exact_mod_cast (show (r.num:ℚ)*(N:ℚ)=(r.den:ℚ)*(v:ℚ) by simpa only [mul_comm (r.den:ℚ)] using H)
  apply both_types tag onto lo hi
  intro i full
  have prime := (Nat.mem_primeFactors.mp i.property).1
  apply full_prime A tag sign lo hi pos sum diff i prime (split i) (norm i) _ full nonzero rat
  intro k ne
  simpa only [norm,Int.natAbs_natCast] using
    (Nat.coprime_primes prime (Nat.mem_primeFactors.mp k.property).1).mpr
      (show (i:ℕ)≠(k:ℕ) from fun eq => ne (Subtype.ext eq.symm))

/-- Replacing the chosen split component inverts the unit-circle phase.
The second factor in each trace identity is the corresponding reciprocal cubic. -/
theorem reciprocal_cubics {R : Type*} [CommRing R] {h k : R} (inv : h*k=1) :
    h^3*cyc k= -(h^3+h^2-2*h-1) ∧ h^3*other k= -(2*h^3+h^2-h-1) := by
  constructor
  · unfold cyc
    calc _ = (h*k)^3+2*h*(h*k)^2-h^2*(h*k)-h^3 := by ring
         _ = _ := by rw [inv]; ring
  · unfold other
    calc _ = (h*k)^3+h*(h*k)^2-h^2*(h*k)-2*h^3 := by ring
         _ = _ := by rw [inv]; ring

/-- At every physical full prime the two assignments are exclusive:
the grid already excludes 13 at a prime avoiding both corner offsets. -/
theorem disjoint_factors {p : ℕ} (prime : p.Prime) (odd : p≠2) (unram : p≠13) (r : ℚ) :
    ¬((p:ℤ) ∣ mixedLeftCubic r.num r.den ∧ (p:ℤ) ∣ mixedRightCubic r.num r.den) := by
  let _ : Fact p.Prime := ⟨prime⟩
  let n : ZMod p := r.num
  let d : ZMod p := r.den
  rintro ⟨k,l⟩
  have K : mixedLeftCubic n d=0 := by
    simpa [n,d,mixedLeftCubic] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr k
  have L : mixedRightCubic n d=0 := by
    simpa [n,d,mixedRightCubic] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr l
  have q {m : ℕ} (hm : m.Prime) (ne : p≠m) : (m:ZMod p)≠0 := by
    intro z
    exact ne ((Nat.prime_dvd_prime_iff_eq prime hm).mp ((ZMod.natCast_eq_zero_iff m p).mp z))
  have two : (2:ZMod p)≠0 := q (m:=2) Nat.prime_two odd
  have th : (13:ZMod p)≠0 := q (m:=13) (by decide) unram
  unfold mixedLeftCubic at K
  unfold mixedRightCubic at L
  have split : (2:ZMod p)^3*(n*(n-d)*(n+d))=0 := by linear_combination L-K
  have B := (mul_eq_zero.mp split).resolve_left (pow_ne_zero 3 two)
  have dn : d≠0 := by
    intro z
    have X : n^3=0 := (mul_eq_zero.mp (show (2:ZMod p)^3*n^3=0 by rw [z] at K; linear_combination K)).resolve_left (pow_ne_zero 3 two)
    have D := (ZMod.natCast_eq_zero_iff r.den p).mp z
    have I := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp (by by_contra hn; exact pow_ne_zero 3 hn X))
    exact prime.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd I D)
  rcases mul_eq_zero.mp B with B|B
  · rcases mul_eq_zero.mp B with B|B
    · apply (mul_ne_zero th (pow_ne_zero 3 dn))
      rw [B] at K
      linear_combination -K
    · rw [sub_eq_zero.mp B] at K
      exact pow_ne_zero 3 dn (by linear_combination -K)
  · rw [show n= -d by linear_combination B] at K
    exact pow_ne_zero 3 dn (by linear_combination -K)

#print axioms reciprocal_cubics
#print axioms disjoint_factors

#print axioms positive_iff
#print axioms positive_primes
end MagicSquareCenter.MixedFullRow
