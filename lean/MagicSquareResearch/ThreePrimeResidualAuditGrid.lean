import MagicSquareResearch.ThreePrimeResidualAuditAxes
import MagicSquareResearch.ThreePrimeResidualAuditLast

/-! Primitive-grid consequence of three unconditional weighted layout exclusions. -/
namespace ThreePrimeResidual.Audit

open MagicSquareCenter

theorem layout_of_same_pairs {a b c d x y : ℤ} (hc : SamePair |a| |b| |x| |y|)
    (he : SamePair |c| |d| |x+y| |x-y|) : Layout a b c d := by
  have oriented {u v : ℤ} (hu : |u|=|a|) (hv : |v|=|b|)
      (he : SamePair |c| |d| |u+v| |u-v|) : Layout a b c d := by
    rcases he with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨u,v,abs_eq_abs.mp hu,abs_eq_abs.mp hv,abs_eq_abs.mp hc,abs_eq_abs.mp hd⟩
    · exact ⟨u,-v,abs_eq_abs.mp hu,abs_eq_abs.mp (by simpa only [abs_neg] using hv),
        abs_eq_abs.mp (by simpa only [sub_eq_add_neg] using hc),
        abs_eq_abs.mp (by simpa only [sub_neg_eq_add] using hd)⟩
  rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact oriented ha.symm hb.symm he
  · exact oriented ha.symm hb.symm (by simpa only [add_comm y x,abs_sub_comm y x] using he)

/-- Neither CFC orientation nor the complementary-axis EEE form can realize
the four physical offset pairs, for any choice of Gaussian generators. -/
theorem primitive_grid_avoids_three {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    {w : Fin 4 → G} (form : (∃ t, w = AuditAxes.column t a b c) ∨ w = AuditLast.column a b c) :
    let d := fun j => |offset (w j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have Q := primitive_center_prime_mod_four hq qe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  dsimp only
  rintro ⟨corners,edges⟩
  have H := layout_of_same_pairs corners edges
  rcases form with ⟨t,rfl⟩|rfl
  · exact AuditAxes.cfc_no_layout hp hq hr pq pr qr (by omega) (by omega) na nb nc t H
  · exact AuditLast.no_layout hp hq hr pq pr qr P Q R na nb nc H

#print axioms primitive_grid_avoids_three
end ThreePrimeResidual.Audit
