import MagicSquareResearch.CenterFourFactors

/-! Transfer from primitive two-prime exclusions to arbitrary center roots. -/
namespace MagicSquareCenter

theorem primitive_support_card {d : ℕ} (C : PrimitiveCenter d)
    (two : ∀ p q k l : ℕ, p.Prime → q.Prime → p≠q → k≠0 → l≠0 →
      d ≠ p^k*q^l) : 3 ≤ d.primeFactors.card := by
  have pos : 0<d := by obtain ⟨_,_,pos,_⟩ := C; exact pos
  have eq : d = ∏ p ∈ d.primeFactors, p^d.factorization p :=
    (Nat.prod_factorization_pow_eq_self pos.ne').symm
  have prime (p : ℕ) (h : p∈d.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have exp (p : ℕ) (h : p∈d.primeFactors) :=
    (prime p h).factorization_pos_of_dvd pos.ne' (Nat.mem_primeFactors.mp h).2.1
  by_contra! h
  have parts : d.primeFactors.card=0 ∨ d.primeFactors.card=1 ∨ d.primeFactors.card=2 := by omega
  rcases parts with z|o|t
  · have one : d=1 := by simpa [Finset.card_eq_zero.mp z] using eq
    exact primitive_center_ne_one (one ▸ C)
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp o
    have mem : p∈d.primeFactors := by simp [hp]
    exact primitive_center_not_prime_power (prime p mem) (exp p mem) ((by simpa [hp] using eq : d=p^d.factorization p) ▸ C)
  · obtain ⟨p,q,pq,hp⟩ := Finset.card_eq_two.mp t
    have pm : p∈d.primeFactors := by simp [hp]
    have qm : q∈d.primeFactors := by simp [hp]
    exact two p q _ _ (prime p pm) (prime q qm) pq (exp p pm).ne' (exp q qm).ne'
      (by simpa [hp,pq] using eq)

theorem split_support_of_primitive {e d : ℕ} (he : 0<e) (D : d∣e) (C : PrimitiveCenter d) :
    d.primeFactors ⊆ (splitPrimeFactors e).toFinset := by
  obtain ⟨a,b,_,_,S,P⟩ := C
  intro p h
  obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp h
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  exact ⟨(Nat.mem_primeFactorsList he.ne').mpr ⟨hp,pd.trans D⟩,
    by simpa using primitive_center_prime_mod_four hp pd P S⟩

theorem support_of_two_prime_exclusion {e : ℕ} (H : AdmissibleCenter e)
    (two : ∀ p q k l : ℕ, p.Prime → q.Prime → p≠q → k≠0 → l≠0 →
      ¬ PrimitiveCenter (p^k*q^l)) : 3 ≤ (splitPrimeFactors e).toFinset.card := by
  have he : 0<e := by obtain ⟨_,_,he,_⟩ := H; exact he
  obtain ⟨d,D,C⟩ := primitive_divisor H
  exact (primitive_support_card C (fun p q k l hp hq pq hk hl eq =>
    two p q k l hp hq pq hk hl (eq ▸ C))).trans (Finset.card_le_card (split_support_of_primitive he D C))

theorem not_admissible_two_powers_of {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k l : ℕ)
    (two : ∀ i j : ℕ, i≠0 → j≠0 → ¬ PrimitiveCenter (p^i*q^j)) :
    ¬ AdmissibleCenter (p^k*q^l) := by
  intro H
  obtain ⟨d,D,C⟩ := primitive_divisor H
  obtain ⟨u,v,U,V,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul D
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp U
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp V
  by_cases iz : i=0
  · by_cases jz : j=0
    · exact primitive_center_ne_one (by simpa [iz,jz] using C)
    · exact primitive_center_not_prime_power hq (Nat.pos_of_ne_zero jz) (by simpa [iz] using C)
  · by_cases jz : j=0
    · exact primitive_center_not_prime_power hp (Nat.pos_of_ne_zero iz) (by simpa [jz] using C)
    · exact two i j iz jz C

#print axioms support_of_two_prime_exclusion
#print axioms not_admissible_two_powers_of
end MagicSquareCenter
