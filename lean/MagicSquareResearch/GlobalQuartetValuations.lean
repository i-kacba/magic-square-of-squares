import MagicSquareResearch.GlobalQuartetFactors
import Mathlib.RingTheory.Multiplicity

/-! Gaussian prime multiplicities of the two integers in the numerator
and denominator of an opposite-pair phase. -/

namespace GlobalQuartet

private def N (w : GaussianInt) := w.norm.natAbs

private theorem Nmul (u v : GaussianInt) : N (u*v)=N u*N v := by
  simp [N,Int.natAbs_mul]

private theorem Npow (u : GaussianInt) (n : ℕ) : N (u^n)=N u^n := by
  induction n with
  | zero => simp [N]
  | succ n ih => simp only [pow_succ,Nmul,ih]

private theorem Ndvd {u v : GaussianInt} (h : u ∣ v) : N u ∣ N v := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨_,Nmul _ _⟩

private theorem prime_norm {p : ℕ} (hp : p.Prime) {u : GaussianInt} (h : N u=p) : Prime u := by
  apply Irreducible.prime
  refine ⟨fun unit => hp.ne_one (h.symm.trans (Zsqrtd.norm_eq_one_iff.mpr unit)),?_⟩
  intro x y heq
  have E : N x*N y=p := (Nmul _ _).symm.trans ((congrArg N heq.symm).trans h)
  rcases (Nat.dvd_prime hp).mp (show N x∣p from ⟨_,E.symm⟩) with one|eq
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp one)
  · rw [eq] at E
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp
      (Nat.eq_of_mul_eq_mul_left hp.pos (E.trans (mul_one p).symm)))

/-- If the entire available exponent occurs in w, none occurs in the
conjugate. The free-of-p hypothesis is at this one rational prime. -/
theorem extreme_multiplicities {p e : ℕ} {π w : GaussianInt} (hp : p.Prime)
    (he : e≠0) (pe : p∣e) (hn : π.norm.natAbs=p) (hw : w.norm.natAbs=e^2)
    (free : ¬(p:GaussianInt) ∣ w) (powD : π^(2*e.factorization p) ∣ w) :
    multiplicity π w=2*e.factorization p ∧ multiplicity (star π) w=0 := by
  let n := 2*e.factorization p
  have hpN : N π=p := hn
  have hs : N (star π)=p := by simpa [N] using hn
  have bar := prime_norm hp hs
  have cap : ¬p^(n+1) ∣ N w := by
    change ¬p^(n+1) ∣ w.norm.natAbs
    rw [hw,hp.pow_dvd_iff_le_factorization (pow_ne_zero _ he)]
    simp [n,Nat.factorization_pow,Finsupp.smul_apply]
  refine ⟨multiplicity_eq_of_dvd_of_not_dvd powD (fun h => cap (by
    simpa only [Npow,hpN] using Ndvd h)),multiplicity_eq_zero.mpr ?_⟩
  obtain ⟨y,hy⟩ := powD
  have prod : (p:GaussianInt)=π*star π := by
    rw [←hn,←Int.cast_natCast,GaussianInt.abs_natCast_norm,Zsqrtd.norm_eq_mul_conj]
  intro dvd
  rcases bar.dvd_mul.mp (hy ▸ dvd) with a|b
  · have one := bar.dvd_of_dvd_pow a
    have d2 : (p:GaussianInt) ∣ π^2 := by rw [prod,pow_two]; exact mul_dvd_mul_left _ one
    have kpos := hp.factorization_pos_of_dvd he pe
    exact free (d2.trans ((pow_dvd_pow π (show 2≤n by dsimp [n]; omega)).trans ⟨y,hy⟩))
  · have py : p ∣ N y := hs ▸ Ndvd b
    apply cap
    rw [hy,Nmul,Npow,hpN,pow_succ]
    exact mul_dvd_mul_left _ py

/-- This is the exponent of π in the quotient w/conj(w), computed from
the two actual Gaussian integers. -/
noncomputable def phaseExponent (π w : GaussianInt) : ℤ :=
  (multiplicity π w:ℤ) - (multiplicity π (star w):ℤ)

theorem phaseExponent_conjugate (π w : GaussianInt) :
    phaseExponent π w=(multiplicity π w:ℤ)-(multiplicity (star π) w:ℤ) := by
  have H := multiplicity_map_eq (starRingAut : GaussianInt ≃+* GaussianInt)
    (a:=π) (b:=star w)
  simpa [phaseExponent,eq_comm] using congrArg (fun n : ℕ => (multiplicity π w:ℤ)-(n:ℤ)) H.symm

#print axioms extreme_multiplicities
#print axioms phaseExponent_conjugate

end GlobalQuartet
