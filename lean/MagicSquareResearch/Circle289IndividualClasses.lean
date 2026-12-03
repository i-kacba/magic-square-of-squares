import MagicSquareResearch.Circle289Individual
import Mathlib.Data.Nat.Squarefree

/-! Signed square classes of the two complementary split quartics. -/
namespace MagicSquareCircle289Individual

def leftQ {R : Type*} [CommRing R] (m n : R) := (16*m^2-n^2)*(m^2-16*n^2)
def rightQ {R : Type*} [CommRing R] (m n : R) := (25*m^2-9*n^2)*(9*m^2-25*n^2)

private theorem homogeneous_prime {m n : ℤ} (cop : IsCoprime m n) {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ leftQ m n) (hb : (p:ℤ) ∣ rightQ m n) : p ∣ 2737 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := m
  let v : ZMod p := n
  have A : leftQ u v=0 := by
    simpa [leftQ,u,v] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ha
  have B : rightQ u v=0 := by
    simpa [rightQ,u,v] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb
  obtain ⟨a,b,c⟩ := cop
  have prim : (a:ZMod p)*u+(b:ZMod p)*v=1 := by simpa [u,v] using congrArg (fun x:ℤ => (x:ZMod p)) c
  unfold leftQ at A
  unfold rightQ at B
  have E : (2737:ZMod p)*17*u^2*v^2=0 := by linear_combination -225*A+16*B
  rcases mul_eq_zero.mp E with e | e
  · rcases mul_eq_zero.mp e with e | e
    · rcases mul_eq_zero.mp e with t | t
      · exact (ZMod.natCast_eq_zero_iff ..).mp (by simpa using t)
      · have d : p ∣ 17 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using t)
        exact d.trans (by decide)
    · have h : u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp e
      have k : v^4=0 := by rw [h] at A B; linear_combination B-14*A
      rw [h,(pow_eq_zero_iff (by decide : 4≠0)).mp k] at prim
      simp only [mul_zero,add_zero] at prim
      exact (zero_ne_one prim).elim
  · have h : v=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp e
    have k : u^4=0 := by rw [h] at A B; linear_combination B-14*A
    rw [h,(pow_eq_zero_iff (by decide : 4≠0)).mp k] at prim
    simp only [mul_zero,add_zero] at prim
    exact (zero_ne_one prim).elim

private theorem core_divides {a b k : ℕ} (core : Squarefree a) (a0 : 0<a)
    (e : a*b=k^2) : a ∣ b := by
  obtain ⟨h,H⟩ := core.isRadical 2 k (e ▸ dvd_mul_right a b)
  refine ⟨h^2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left a0
  rw [e,H]; ring

private theorem squarefree_support {a : ℕ} (ha : Squarefree a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2737) : a ∣ 2737 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simpa using h p hp (by simpa using hd)
    | succ k =>
      exact False.elim (Nat.squarefree_iff_prime_squarefree.mp ha p hp
        (by simpa [pow_two] using ((pow_dvd_pow p (by omega : 2 ≤ k+1+1)).trans hd)))

private theorem mod5 :
    ∀ d m n : ZMod 5, (m≠0 ∨ n≠0) → d≠0 →
      IsSquare (d*leftQ m n) → IsSquare (d*rightQ m n) → IsSquare d := by
  unfold leftQ rightQ IsSquare
  decide +kernel

/-- For nonzero factors, the common signed square class has absolute value
1, 119, 161, or 391. Both homogeneous charts are included. -/
theorem signed_classes {m n : ℤ} (cop : IsCoprime m n)
    (an : leftQ m n≠0) (_bn : rightQ m n≠0) (sq : IsSquare (leftQ m n*rightQ m n)) :
    ∃ d : ℤ, (d.natAbs=1 ∨ d.natAbs=119 ∨ d.natAbs=161 ∨ d.natAbs=391) ∧
      IsSquare (d*leftQ m n) ∧ IsSquare (d*rightQ m n) := by
  let A := leftQ m n
  let B := rightQ m n
  obtain ⟨k,K⟩ := sq.exists_sq
  obtain ⟨a,h,ap,hp,H,core⟩ := Nat.sq_mul_squarefree_of_pos (n:=A.natAbs) (Int.natAbs_pos.mpr an)
  have hq : (h:ℚ)≠0 := by exact_mod_cast hp.ne'
  let d : ℤ := if 0≤A then a else -(a:ℤ)
  have absd : d.natAbs=a := by dsimp [d]; split <;> simp
  have repr : A=d*(h:ℤ)^2 := by
    have eq : ((A.natAbs:ℕ):ℤ)=(h:ℤ)^2*(a:ℤ) := by exact_mod_cast H.symm
    rw [Int.natCast_natAbs] at eq
    dsimp [d]; split
    · next pos => rw [abs_of_nonneg pos] at eq; linarith only [eq]
    · next neg => rw [abs_of_neg (lt_of_not_ge neg)] at eq; linarith only [eq]
  have qa : IsSquare (d*A) := ⟨d*h,by rw [repr]; ring⟩
  have qb : IsSquare (d*B) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(k:ℚ)/h,?_⟩
    push_cast
    field_simp [hq]
    have K' : (A:ℚ)*(B:ℚ)=(k:ℚ)^2 := by exact_mod_cast K
    have R : (A:ℚ)=(d:ℚ)*(h:ℚ)^2 := by exact_mod_cast repr
    rw [R] at K'
    linear_combination K'
  obtain ⟨s,S⟩ := qb.exists_sq
  have E : a*B.natAbs=s.natAbs^2 := by
    simpa [absd,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs S
  have divA : a ∣ A.natAbs := H ▸ dvd_mul_left a (h^2)
  have divB := core_divides core ap E
  have divides := squarefree_support core (fun p pp pa => homogeneous_prime cop pp
    (Int.natCast_dvd.mpr (pa.trans divA)) (Int.natCast_dvd.mpr (pa.trans divB)))
  have choices : ∀ k ∈ (2737:ℕ).divisors,
      k=1 ∨ k=7 ∨ k=17 ∨ k=23 ∨ k=119 ∨ k=161 ∨ k=391 ∨ k=2737 := by decide +kernel
  have red (f : ℤ) (hf : IsSquare f) : IsSquare (f:ZMod 5) := by
    obtain ⟨v,hv⟩ := hf; exact ⟨v,by simp [hv]⟩
  have P : (m:ZMod 5)≠0 ∨ (n:ZMod 5)≠0 := by
    by_contra! h
    obtain ⟨u,v,e⟩ := cop
    have q := congrArg (fun k : ℤ => (k:ZMod 5)) e
    push_cast at q
    rw [h.1,h.2,mul_zero,mul_zero,add_zero] at q
    exact (by decide : (0:ZMod 5) ≠ 1) q
  have ra : IsSquare ((d:ZMod 5)*leftQ (m:ZMod 5) (n:ZMod 5)) := by simpa [A,leftQ] using red _ qa
  have rb : IsSquare ((d:ZMod 5)*rightQ (m:ZMod 5) (n:ZMod 5)) := by simpa [B,rightQ] using red _ qb
  have reject (v : ℕ) (av : a=v) (h0 : (v:ZMod 5)≠0)
      (bad : ¬IsSquare (v:ZMod 5) ∧ ¬IsSquare (-(v:ZMod 5))) : False := by
    by_cases sg : 0≤A
    · have dd : (d:ZMod 5)=(v:ZMod 5) := by simp [d,sg,av]
      rw [dd] at ra rb
      exact bad.1 (mod5 _ _ _ P h0 ra rb)
    · have dd : (d:ZMod 5)=-(v:ZMod 5) := by simp [d,sg,av]
      rw [dd] at ra rb
      exact bad.2 (mod5 _ _ _ P (neg_ne_zero.mpr h0) ra rb)
  refine ⟨d,?_,qa,qb⟩
  rw [absd]
  rcases choices a (Nat.mem_divisors.mpr ⟨divides,by decide⟩) with h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact (reject 7 h (by decide) (by unfold IsSquare; decide +kernel)).elim
  · exact (reject 17 h (by decide) (by unfold IsSquare; decide +kernel)).elim
  · exact (reject 23 h (by decide) (by unfold IsSquare; decide +kernel)).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (reject 2737 h (by decide) (by unfold IsSquare; decide +kernel)).elim

#print axioms signed_classes
end MagicSquareCircle289Individual
