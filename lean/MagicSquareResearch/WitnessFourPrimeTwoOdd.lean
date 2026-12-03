import MagicSquareResearch.WitnessFourPrimeOddInterior

/-! Two odd interior indices in the same row of depth two force nonprimitivity. -/
namespace MagicSquareCenter.Witness.FourPrimeTwoOdd

open MagicSquares.Witness
open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open FourPrimeOddInterior (Interior rawWord)

/-- Either odd interior index in a depth-two row contributes a rational
factor p in the Gaussian word, hence a factor p² in the signed offset. -/
theorem offset_dvd_of_odd_interior {p : ℕ} {P Q R S : G}
    (hN : normZ P=(p:ℤ)) {t : ℕ} (ht : Interior t) (u v w : Bool) :
    (p:ℤ)^2 ∣ offset (rawWord P Q R S t u v w) := by
  apply FullPrime.rational_square_divides_offset
  have E : (p:G)=P*star P := by
    rw [←Int.cast_natCast,←hN,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have B : (p:G) ∣ Physical.block P 4 t := by
    rw [E]
    rcases ht with h|h
    · refine ⟨(star P)^2,?_⟩
      rw [h]
      norm_num [Physical.block]
      all_goals ring
    · refine ⟨P^2,?_⟩
      rw [h]
      norm_num [Physical.block]
      all_goals ring
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left B _) _) _

/-- All six choices of two distinct columns are excluded, independently of
the remaining exponents, the other Gaussian blocks and the row rank. -/
theorem no_two_odd_interiors {p e : ℕ} {P Q R S : G} {t : Fin 4 → ℕ}
    {u v w : Fin 4 → Bool} {a b : ℤ} {i j : Fin 4}
    (hp : p.Prime) (hp₂ : p≠2) (he : p∣e) (hN : normZ P=(p:ℤ))
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (align : ∀ k, |offset (rawWord P Q R S (t k) (u k) (v k) (w k))|=
      |directions a b k|) (hij : i≠j) (hi : Interior (t i)) (hj : Interior (t j)) : False := by
  have D (k : Fin 4) (h : Interior (t k)) : (p:ℤ) ∣ directions a b k := by
    have H := (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans
      (offset_dvd_of_odd_interior (Q:=Q) (R:=R) (S:=S) hN h (u k) (v k) (w k))
    rcases abs_eq_abs.mp (align k).symm with a|a <;> rw [a]
    · exact H
    · exact dvd_neg.mpr H
  exact no_two_directions hp hp₂ hij
    (primitive_center_prime_not_dvd_both_offsets prim hp he) ⟨D i hi,D j hj⟩

#print axioms offset_dvd_of_odd_interior
#print axioms no_two_odd_interiors

end MagicSquareCenter.Witness.FourPrimeTwoOdd

