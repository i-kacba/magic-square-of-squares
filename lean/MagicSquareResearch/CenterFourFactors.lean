import MagicSquareResearch.CenterPrimeSupportExclusion

/-! Possible split factors at the first remaining multiplicity. -/
namespace MagicSquareCenter

private theorem repeated_four {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (H : AdmissibleCenter (p^2*q*r)) : q=r ∧ p≠q := by
  by_cases qr : q=r
  · subst r
    refine ⟨rfl,?_⟩
    rintro rfl
    exact not_admissible_prime_power hp 4 (by convert H using 1 <;> ring)
  by_cases pq : p=q
  · subst q
    exact (not_admissible_pow_mul_prime hp hr 3 (by convert H using 1 <;> ring)).elim
  by_cases pr : p=r
  · subst r
    exact (not_admissible_pow_mul_prime hp hq 3 (by convert H using 1 <;> ring)).elim
  exact (not_admissible_p2qr hp hq hr pq pr qr H).elim

theorem four_split_factors {e : ℕ} (H : AdmissibleCenter e)
    (four : (splitPrimeFactors e).length=4) :
    (splitPrimeFactors e).Nodup ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
      (splitPrimeFactors e).prod=p^2*q^2 := by
  have he : 0 < e := by obtain ⟨_,_,he,_⟩ := H; exact he
  have K := (admissible_iff_split_product he).mp H
  have prime (p : ℕ) (member : p∈splitPrimeFactors e) := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp member).1
  generalize splitPrimeFactors e = L at K prime four ⊢
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp four
  have A := prime a (by simp)
  have B := prime b (by simp)
  have C := prime c (by simp)
  have D := prime d (by simp)
  have pair {x y z : ℕ} (X : x.Prime) (Y : y.Prime) (Z : z.Prime)
      (eq : [a,b,c,d].prod=x^2*y*z) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ [a,b,c,d].prod=p^2*q^2 := by
    obtain ⟨same,ne⟩ := repeated_four X Y Z (eq ▸ K)
    exact ⟨x,y,X,Y,ne,by rw [eq,←same]; ring⟩
  by_cases ab : a=b
  · exact Or.inr (pair A C D (by simp [←ab]; ring))
  by_cases ac : a=c
  · exact Or.inr (pair A B D (by simp [←ac]; ring))
  by_cases ad : a=d
  · exact Or.inr (pair A B C (by simp [←ad]; ring))
  by_cases bc : b=c
  · exact Or.inr (pair B A D (by simp [←bc]; ring))
  by_cases bd : b=d
  · exact Or.inr (pair B A C (by simp [←bd]; ring))
  by_cases cd : c=d
  · exact Or.inr (pair C A B (by simp [←cd]; ring))
  exact Or.inl (by simp [ab,ac,ad,bc,bd,cd])

#print axioms four_split_factors
end MagicSquareCenter
