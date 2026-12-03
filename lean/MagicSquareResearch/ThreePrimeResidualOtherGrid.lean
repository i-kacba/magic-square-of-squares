import MagicSquareResearch.ThreePrimeResidualOther
import MagicSquareResearch.ThreePrimeResidualGrid

/-! The two opposite-edge ECE matrices and their consequence for primitive grids. -/
namespace ThreePrimeResidual.Other
open MagicSquareCenter

def weights (t : Bool) : Fin 3 → Fin 4 → ℤ :=
  ![![-2,-2,-1,-2], ![0,-1,if t then 1 else -1,1], ![-1,1,if t then 1 else -1,0]]

def column (t : Bool) (a b c : G) (j : Fin 4) :=
  factor a 2 (weights t 0 j) * factor b 1 (weights t 1 j) * factor c 1 (weights t 2 j)

private theorem columns_eq (t : Bool) (a b c : G) :
    column t a b c = ![c0 a b c,c1 a b c,edge2 t a b c,edge3 a b c] := by
  funext j
  fin_cases j <;> cases t
  · change (a^0 * (star a)^4) * (b^1 * (star b)^1) * (c^0 * (star c)^2) = c0 a b c
    simp [c0]
  · change (a^0 * (star a)^4) * (b^1 * (star b)^1) * (c^0 * (star c)^2) = c0 a b c
    simp [c0]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = c1 a b c
    simp [c1]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = c1 a b c
    simp [c1]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = edge2 false a b c
    simp [edge2,mul_assoc]
  · change (a^1 * (star a)^3) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = edge2 true a b c
    simp [edge2,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = edge3 a b c
    simp [edge3]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = edge3 a b c
    simp [edge3]

private theorem physical_layout {a b c d x y : ℤ}
    (corners : SamePair |a| |b| |x| |y|) (edges : SamePair |c| |d| |x+y| |x-y|) :
    Layout a b c d := by
  have oriented {u v : ℤ} (ha : |u|=|a|) (hb : |v|=|b|)
      (hc : SamePair |c| |d| |u+v| |u-v|) : Layout a b c d := by
    rcases hc with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨u,v,abs_eq_abs.mp ha,abs_eq_abs.mp hb,abs_eq_abs.mp hc,abs_eq_abs.mp hd⟩
    · refine ⟨u,-v,abs_eq_abs.mp ha,abs_eq_abs.mp (by simpa only [abs_neg] using hb),?_,?_⟩
      · exact abs_eq_abs.mp (by simpa only [sub_eq_add_neg] using hc)
      · exact abs_eq_abs.mp (by simpa only [sub_neg_eq_add] using hd)
  rcases corners with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact oriented ha.symm hb.symm edges
  · exact oriented ha.symm hb.symm (by simpa only [add_comm y x,abs_sub_comm y x] using edges)

/-- The corner and edge pairs in either selected canonical matrix cannot
coincide with those of a primitive square grid with center root p²qr. -/
theorem primitive_grid_avoids_other_ece {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (t : Bool) :
    let d := fun j => |offset (column t a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have Q := primitive_center_prime_mod_four hq qe primitive squares
  have R := primitive_center_prime_mod_four hr re primitive squares
  dsimp only
  rw [columns_eq]
  rintro ⟨corners,edges⟩
  exact excluded hp hq hr pq pr qr P Q (by omega) na nb nc t (physical_layout corners edges)

/-- The two Boolean indices run through all four ECE entries of the
pinned residual table. They select the exceptional edge for r and the
orientation of the q-weight in the intermediate p-column. -/
theorem primitive_grid_avoids_all_ece {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (rAtLast t : Bool) :
    let w := if rAtLast then column t a b c else ThreePrimeResidual.column t a b c
    let d := fun j => |offset (w j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  cases rAtLast
  · exact primitive_grid_avoids_ece he hp hq hr pq pr qr primitive squares na nb nc t
  · exact primitive_grid_avoids_other_ece he hp hq hr pq pr qr primitive squares na nb nc t

#check primitive_grid_avoids_all_ece
#print axioms primitive_grid_avoids_other_ece
#print axioms primitive_grid_avoids_all_ece
end ThreePrimeResidual.Other
