import MagicSquareResearch.FiveFactorPrimitivity
import MagicSquareResearch.MixedPhaseDenominatorBinary

/-! Exact denominator tests for the first two surviving multiplicity patterns. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GaussianWords

/-- At e=p³qr the four reduced denominators recover p². At e=p²q²r
the same computation returns p², q² or (pq)². -/
theorem five_factor_denominator_values {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r i j : ℕ} (center : g 1 1=(e:ℤ)^2) (root : e=p^i*q^j*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (family : (i=3 ∧ j=1) ∨ (i=2 ∧ j=2)) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    if i=3 then denominatorOverlap D=p^2 else
      denominatorOverlap D=p^2 ∨ denominatorOverlap D=q^2 ∨ denominatorOverlap D=(p*q)^2 := by
  intro D
  obtain ⟨he,normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  have P := primitive_three_prime_powers_of_total_five lines distinct sq center
    (show e=p^i*q^j*r^1 by simpa using root) hp hq hr (by rcases family with h|h <;> omega)
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  have prim : Primitive (grid ((e:ℤ)^2) a b) := normal ▸ P
  have inj : (grid ((e:ℤ)^2) a b).Injective2 := normal ▸ distinct
  have square : ∀ u v, PositiveSquare (grid ((e:ℤ)^2) a b u v) := normal ▸ sq
  have ip : i≠0 := by rcases family with h|h <;> omega
  have jp : j≠0 := by rcases family with h|h <;> omega
  have support : e.primeFactors={p,q,r} := by
    rw [root,Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero,Nat.primeFactors_mul
      (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),Nat.primeFactors_prime_pow ip hp,
      Nat.primeFactors_prime_pow jp hq,hr.primeFactors]
    ext t
    simp
  have small : e.primeFactors.card≤3 := by simp [support,pq,pr,qr]
  have f (t : ℕ) : e.factorization t=(if t=p then i else 0)+(if t=q then j else 0)+(if t=r then 1 else 0) := by
    rw [root,Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      hp.factorization_pow,hq.factorization_pow,hr.factorization]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    have swap (u v n : ℕ) : (if u=v then n else 0)=(if v=u then n else 0) := by
      by_cases h : u=v
      · subst v; rfl
      · simp [h,Ne.symm h]
    rw [swap p t i,swap q t j,swap r t 1]
  let C := denominatorOverlap D
  rcases family with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change C=p^2
    apply one_repeated_prime_overlap he prim inj square small hp
    · simp [f,pq,pr]
    · intro t _ nt
      rw [f]
      by_cases qt : t=q
      · subst t
        simp [nt,qr]
      · rw [if_neg nt,if_neg qt]
        split <;> decide
  · simp only [show (2:ℕ)≠3 by decide,if_false]
    obtain ⟨π,idx,norm,bound,fit⟩ := physical_words he prim square
    have cp : C≠0 := (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Rat.den_pos _)))).ne'
    have nz : C≠1 := by
      intro one
      have B := (binary_iff_denominator_overlap_one he prim square π idx norm bound fit).mpr one
      have r4 := rank_four_of_binary_indices he prim inj square π idx norm bound fit B
      have cols := (valuationMatrix e idx).rank_le_card_height
      rw [r4,Fintype.card_coe] at cols
      omega
    have exponent (t : ℕ) : C.factorization t=0 ∨ C.factorization t=2 := by
      by_cases M : t∈e.primeFactors
      · let l : e.primeFactors := ⟨t,M⟩
        have cap : e.factorization l≤3 := by
          change e.factorization t≤3
          rw [f]
          by_cases tp : t=p
          · subst t
            simp [pq,pr]
          by_cases tq : t=q
          · subst t
            simp [tp,qr]
          · rw [if_neg tp,if_neg tq]
            split <;> decide
        have E := overlap_exponent_of_depth_le_three he prim square π idx norm bound fit l cap
        change C.factorization t=_ at E
        split at E <;> omega
      · have cd : C∣e^2 := overlap_dvd_center_sq he prim
        by_cases ht : t.Prime
        · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd (fun h => M
            (Nat.mem_primeFactors.mpr ⟨ht,ht.dvd_of_dvd_pow (h.trans cd),he.ne'⟩)))
        · exact Or.inl (Nat.factorization_eq_zero_of_not_prime _ ht)
    have away (t : ℕ) (np : t≠p) (nq : t≠q) : C.factorization t=0 := by
      rcases exponent t with z|two
      · exact z
      have cd := (Nat.factorization_le_iff_dvd cp (pow_ne_zero 2 he.ne')).mpr (overlap_dvd_center_sq he prim)
      have V := cd t
      change C.factorization t≤(e^2).factorization t at V
      have tr : t=r := by
        by_contra nr
        simp [two,Nat.factorization_pow,f,np,nq,nr] at V
      subst t
      let l : e.primeFactors := ⟨r,by simp [support]⟩
      apply (binary_row_iff_overlap_zero he prim square π idx norm bound fit l).mp
      intro k
      have H : e.factorization l=1 := by change e.factorization r=1; simp [f,np,nq]
      have N := bound l k
      omega
    have reconstruct : C=p^(C.factorization p)*q^(C.factorization q) := by
      apply Nat.factorization_inj cp (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
      ext t
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        hp.factorization_pow,hq.factorization_pow,Finsupp.add_apply]
      by_cases tp : t=p
      · subst t
        simp [pq]
      by_cases tq : t=q
      · subst t
        simp [tp]
      · simp [tp,tq,away t tp tq]
    rcases exponent p with vp|vp <;> rcases exponent q with vq|vq <;> rw [vp,vq] at reconstruct
    · exact (nz (by simpa using reconstruct)).elim
    · exact Or.inr (Or.inl (by simpa using reconstruct))
    · exact Or.inl (by simpa using reconstruct)
    · exact Or.inr (Or.inr (by simpa [mul_pow] using reconstruct))

#print axioms five_factor_denominator_values
end MagicSquareCenter.PhaseRelations
