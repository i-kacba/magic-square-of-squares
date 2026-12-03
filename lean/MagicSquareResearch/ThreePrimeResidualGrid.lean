import MagicSquareResearch.ThreePrimeResidualWeights
import MagicSquareResearch.ResidueBranches

/-! The two weighted exclusions in the normal form for a primitive nine-square grid. -/
namespace ThreePrimeResidual
open MagicSquareCenter

def SamePair (a b x y : ℤ) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private theorem abs_pair (x y : ℤ) : SamePair |x+y| |x-y| (|x|+|y|) |(|x|-|y|)| := by
  unfold SamePair
  simp only [abs_eq_max_neg]
  omega

/-- Neither weighted orbit can be the two diagonal and two axial offset
pairs of a primitive square grid with center root p²qr. The split-prime
requirements follow from the primitive grid itself. -/
theorem primitive_grid_avoids_ece {e p q r : ℕ} (he : e=p^2*q*r)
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
  have excluded := excluded_weighted_classes hp hq hr pq pr qr P Q (by omega) na nb nc t
  dsimp only at excluded ⊢
  rintro ⟨corners,edges⟩
  apply excluded
  have reversed : |(|y|-|x|)|=|(|x|-|y|)| := abs_sub_comm ..
  have layout := abs_pair x y
  unfold SamePair at corners edges layout
  grind

#check primitive_grid_avoids_ece
#print axioms primitive_grid_avoids_ece
end ThreePrimeResidual
