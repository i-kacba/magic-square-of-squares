import MagicSquareResearch.EFEExceptionalBounds
import MagicSquareResearch.Balance
import MagicSquareResearch.ResidueBranches

/-! The sign exclusion for the third EFE matrix at a primitive grid center. -/
namespace ThreePrimeResidual.EFEExceptional
open MagicSquareCenter

theorem third_negative_grid {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (items : (grid ((e:ℤ)^2) x y).Injective2)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (o : Orientation) (ho : o.delta = -1)
    (h : Signed o (offset (w0 a b c)) (offset (w1 .third a b c))
      (offset (w2 .third a b c)) (offset (w3 .third a b c))) : False := by
  have pe : p ∣ e := by
    rw [he,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have Q := primitive_center_prime_mod_four hq qe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  have ne : 0<e := he ▸ Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  have qfac : e=q^1*(p^2*r) := by rw [he,pow_one]; ac_rfl
  have Qcap : q^2 < 3*(p^2*r)^2 := by
    simpa using primitive_prime_power_balance ne hq (by decide : 0<1) qfac items squares primitive
  obtain ⟨hP,hR⟩ := third_negative_heights hp hq hr pq pr qr
    (by omega) (by omega) (by omega) na nb nc o ho h
  exact third_negative_of_balance
    (by exact_mod_cast (show 5≤p by have := hp.two_le; omega))
    (by exact_mod_cast hr.pos) hP hR (by exact_mod_cast Qcap)

#print axioms third_negative_grid
end ThreePrimeResidual.EFEExceptional

