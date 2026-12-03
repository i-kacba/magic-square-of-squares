import MagicSquareResearch.ThreePrimeMagicNumbersEEE
import MagicSquareResearch.ThreePrimeMagicNumbersPhysical
import MagicSquareResearch.Balance
import MagicSquareResearch.ResidueBranches

/-! The two EEE exclusions for both physical orders of a primitive grid. -/

namespace ThreePrimeResidual.MagicNumbers
open MagicSquareCenter Audit

/-- Both published EEE rows have an unconditional exclusion in the
primitive nine-distinct-positive-squares grid. -/
theorem primitive_grid_avoids_eee (m : EEE) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Physical.Fits (namedWord m.name a b c) x y := by
  intro fit
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have Q := primitive_center_prime_mod_four hq qe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  have p5 : 5≤p := by have := hp.two_le; omega
  have L := layout_of_fits fit
  cases m
  · exact square_no_layout hp hq hr pq pr p5 (by omega) na nb nc L
  · have epos : 0<e := by
      rw [he]
      exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
    have H := primitive_prime_power_balance epos hp (by decide : 0<2)
      (by simpa only [mul_assoc] using he : e=p^2*(q*r)) distinct squares primitive
    have bound : (p:ℤ)^4 < 3*((q:ℤ)*(r:ℤ))^2 := by
      exact_mod_cast (show p^4 < 3*(q*r)^2 by simpa only [←pow_mul,Nat.reduceMul] using H)
    exact fourth_no_layout hp hq hr pq pr qr p5 (by omega) (by omega) (by omega)
      na nb nc bound L

#print axioms primitive_grid_avoids_eee
end ThreePrimeResidual.MagicNumbers

