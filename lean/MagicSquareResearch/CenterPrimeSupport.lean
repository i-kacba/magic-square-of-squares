import MagicSquareResearch.CenterDistinctSupport
import MagicSquareResearch.TwoPrimeIntermediateExclusion

/-! Prime support of the given root at every scale. -/
namespace MagicSquareCenter

theorem not_admissible_two_prime_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (k l : ℕ) : ¬ AdmissibleCenter (p^k*q^l) := by
  by_cases eq : p=q
  · subst q
    simpa [pow_add] using not_admissible_prime_power hp (k+l)
  exact not_admissible_two_powers_of hp hq k l (fun i j hi hj =>
    primitive_center_ne_two_prime hp hq eq (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj))

/-- Every grid needs at least three distinct split primes. If exactly three
occur in its center root, their exponents sum to at least five. -/
theorem center_prime_support {e : ℕ} (H : AdmissibleCenter e) :
    3 ≤ (splitPrimeFactors e).toFinset.card ∧
    4 ≤ (splitPrimeFactors e).length ∧
    ((splitPrimeFactors e).toFinset.card=3 → 5 ≤ (splitPrimeFactors e).length) := by
  refine ⟨support_of_two_prime_exclusion H (fun _ _ _ _ hp hq pq hk hl =>
    primitive_center_ne_two_prime hp hq pq (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl)),
    split_length_ge_four H,?_⟩
  intro card
  by_contra! h
  have K := split_length_ge_four H
  have four : (splitPrimeFactors e).length=4 := by omega
  rcases four_split_factors H four with nd|⟨p,q,hp,hq,_,prod⟩
  · have eq := List.toFinset_card_of_nodup nd
    omega
  · have he : 0<e := by obtain ⟨_,_,he,_⟩ := H; exact he
    exact not_admissible_two_prime_powers hp hq 2 2 (prod ▸ (admissible_iff_split_product he).mp H)

end MagicSquareCenter

namespace MagicSquares
open MagicSquareCenter

/-- All eight magic lines and the actual center entry of the original natural array. -/
theorem center_root_admissible {m : Fin 3 → Fin 3 → ℕ} {t e : ℕ} (inj : m.Injective2)
    (sq : ∀ i j, 0 < m i j ∧ IsSquare (m i j))
    (rows : ∀ i, ∑ j, m i j=t) (cols : ∀ j, ∑ i, m i j=t)
    (diag : m 0 0+m 1 1+m 2 2=t) (anti : m 0 2+m 1 1+m 2 0=t)
    (center : m 1 1=e^2) : AdmissibleCenter e := by
  let g (i j : Fin 3) : ℤ := m i j
  have lines : Lines g (t:ℤ) := by
    refine ⟨fun i => ?_,fun j => ?_,?_,?_⟩
    · dsimp [g]; exact_mod_cast rows i
    · dsimp [g]; exact_mod_cast cols j
    · dsimp [g]; exact_mod_cast diag
    · dsimp [g]; exact_mod_cast anti
  have ce : g 1 1=(e:ℤ)^2 := by dsimp [g]; exact_mod_cast center
  have board := ((lines_iff g (t:ℤ)).mp lines).2
  rw [ce] at board
  have pos := (sq 1 1).1
  refine ⟨g 0 0-(e:ℤ)^2,g 0 2-(e:ℤ)^2,Nat.pos_of_ne_zero (fun hz => by simp [center,hz] at pos),?_,?_⟩
  · rw [←board]
    exact fun _ _ _ _ eq => inj (Int.natCast_inj.mp eq)
  · rw [←board]
    intro i j
    obtain ⟨positive,n,E⟩ := sq i j
    exact ⟨by dsimp [g]; exact_mod_cast positive,n,by dsimp [g]; rw [E]; push_cast; ring⟩

theorem center_root_prime_support {m : Fin 3 → Fin 3 → ℕ} {t e : ℕ} (inj : m.Injective2)
    (sq : ∀ i j, 0 < m i j ∧ IsSquare (m i j))
    (rows : ∀ i, ∑ j, m i j=t) (cols : ∀ j, ∑ i, m i j=t)
    (diag : m 0 0+m 1 1+m 2 2=t) (anti : m 0 2+m 1 1+m 2 0=t)
    (center : m 1 1=e^2) :
    3 ≤ (splitPrimeFactors e).toFinset.card ∧ 4 ≤ (splitPrimeFactors e).length ∧
    ((splitPrimeFactors e).toFinset.card=3 → 5 ≤ (splitPrimeFactors e).length) :=
  center_prime_support (center_root_admissible inj sq rows cols diag anti center)

#print axioms MagicSquareCenter.not_admissible_two_prime_powers
#print axioms MagicSquareCenter.center_prime_support
#print axioms center_root_prime_support
end MagicSquares
