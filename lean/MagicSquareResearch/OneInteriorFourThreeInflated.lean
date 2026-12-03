import MagicSquareResearch.OneInteriorFourThreeBlocks

/-! The exact relation to the ordinary dense-block pattern has shared prime support. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary

def inflated (P : G) (A : Fin 3 → G) : Fin 3 → G :=
  ![P^2*A 0,star P*A 1,P*A 2]

/-- Absorbing the strict row gives the usual three-row words after a
common rational scale. This operation preserves phases. -/
theorem inflated_word (P : G) (A : Fin 3 → G) (j : Fin 4) :
    value (inflated P A) (digits j)=((normZ P:G)^2)*word P A j := by
  have E : (normZ P:G)=P*star P := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  rw [E]
  fin_cases j <;> simp [inflated,value,digits,part,word,specialPart,star_pow,star_mul] <;> ring

/-- The shared exceptional prime prevents using the coprime
SquarefreeDenseBlocks physical exclusion after absorption. -/
theorem inflated_has_shared_prime {P : G} {p : ℕ} (big : 1<p) (norm : normZ P=p)
    (A : Fin 3 → G) : ¬Blocks (inflated P A) := by
  intro b
  have d₀ : p∣(normZ (inflated P A 0)).natAbs := by
    change p∣(normZ (P^2*A 0)).natAbs
    rw [normZ_mul,normZ_pow,norm,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact (dvd_pow_self p (by decide : 2≠0)).trans (dvd_mul_right ..)
  have d₁ : p∣(normZ (inflated P A 1)).natAbs := by
    change p∣(normZ (star P*A 1)).natAbs
    rw [normZ_mul,normZ_star,norm,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right ..
  have H := Nat.dvd_gcd d₀ d₁
  rw [(b.cop 0 1 (by decide)).gcd_eq_one] at H
  exact big.ne' (Nat.dvd_one.mp H)

#print axioms inflated_word
#print axioms inflated_has_shared_prime
end MagicSquareCenter.OneInteriorFourThree

