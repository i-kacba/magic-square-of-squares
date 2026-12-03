import MagicSquareResearch.ThreePrimeSquareRemaining
import MagicSquareResearch.ThreePrimeStageSix

/-! Exclusion of every primitive square with center root p²qr at unrestricted height. -/
namespace MagicSquareCenter
open ThreePrimeResidual ThreePrimeResidual.Physical

theorem primitive_center_ne_p2qr {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e p q r : ℕ} (center : g 1 1=(e:ℤ)^2) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) : e≠p^2*q*r := by
  intro he
  obtain ⟨S,member⟩ := primitive_square_remaining_cases lines prim inj sq center he hp hq hr pq pr qr
  have E : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
    calc g=grid (g 1 1) _ _ := ((lines_iff g s).mp lines).2
         _=_ := congrArg (fun n => grid n (g 0 0-g 1 1) (g 0 2-g 1 1)) center
  have split {v : ℕ} (prime : v.Prime) (dvd : v∣e) : v%4=1 :=
    primitive_center_prime_mod_four prime dvd (E ▸ prim) (E ▸ sq)
  have pd : p∣e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qd : q∣e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have rd : r∣e := by rw [he]; exact dvd_mul_left r _
  exact StageSix.certified_square_avoids S hp hq hr pq pr qr (split hp pd) (split hq qd) (split hr rd) member

/-- Any witness to the official proposition has a minimal primitive representative
whose center avoids this family for every choice of three different primes. -/
theorem official_requires_center_outside_p2qr (h : type_of% @MagicSquares.exists_magic_square_squares) :
    ∃ (e : ℕ) (a b : ℤ), 0<e ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      (∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ∧ Primitive (grid ((e:ℤ)^2) a b) ∧
      (∀ e', AdmissibleCenter e' → e≤e') ∧
      ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → e≠p^2*q*r := by
  obtain ⟨e,a,b,E,I,Q,P,M⟩ := official_iff_minimal_primitive_centered.mp h
  refine ⟨e,a,b,E,I,Q,P,M,?_⟩
  intro p q r hp hq hr pq pr qr
  exact primitive_center_ne_p2qr (grid_lines _ _ _) P I Q rfl hp hq hr pq pr qr

#print axioms primitive_center_ne_p2qr
#print axioms official_requires_center_outside_p2qr
end MagicSquareCenter
