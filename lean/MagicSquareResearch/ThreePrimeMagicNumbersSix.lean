import MagicSquareResearch.ThreePrimeMagicNumbersGrid
import MagicSquareResearch.ThreePrimeMagicNumbersCross

/-! The six previous MagicNumbers names in the sixteen-row residual list. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit MagicSquareCenter

def previousNames : List String := [
  EEE.square.name, EEE.fourth.name, Paired.cffCross.name,
  Paired.cffLike.name, Paired.effCross.name, Paired.effLike.name]

theorem previousNames_count : previousNames.length=6 ∧ previousNames.Nodup := by decide

/-- All six named layouts are ruled out for the primitive positive-square
grid with nine distinct cells and center root p²qr. -/
theorem primitive_grid_avoids_six {name : String} (listed : name ∈ previousNames)
    {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    {x y : ℤ} (primitive : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Physical.Fits (namedWord name a b c) x y := by
  have pe : p ∣ e := by
    rw [he,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have P := primitive_center_prime_mod_four hp pe primitive squares
  have p5 : 5≤p := by have := hp.two_le; omega
  have po : p%2=1 := by omega
  simp only [previousNames,List.mem_cons,List.mem_nil_iff,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact primitive_grid_avoids_eee .square he hp hq hr pq pr qr primitive distinct squares na nb nc
  · exact primitive_grid_avoids_eee .fourth he hp hq hr pq pr qr primitive distinct squares na nb nc
  · exact primitive_grid_avoids_cross false he hp hq hr P distinct na nb nc
  · exact primitive_grid_avoids_like false he hp hq hr p5 po distinct na nb nc
  · exact primitive_grid_avoids_cross true he hp hq hr P distinct na nb nc
  · exact primitive_grid_avoids_like true he hp hq hr p5 po distinct na nb nc

#print axioms previousNames_count
#print axioms primitive_grid_avoids_six
end ThreePrimeResidual.MagicNumbers

