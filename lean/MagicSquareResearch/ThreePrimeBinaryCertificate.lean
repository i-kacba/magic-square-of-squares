import MagicSquareResearch.ThreePrimeBinaryGrid
import MagicSquareResearch.ThreePrimeBinaryNamed

/-! A physical switching representative for the four displacements of the grid. -/
namespace ThreePrimeResidual.Physical.Binary
open MagicSquareCenter

def RealizesClass (n : Fin 28) (p q r : ℕ) (x y : ℤ) := ∃ (A : Fin 3 → G) (h : Fin 6),
  Blocks A ∧ (∀ i, normZ (A i)=(![(p:ℤ)^2,(q:ℤ),(r:ℤ)] : Fin 3 → ℤ) (inverseRow h i)) ∧
  Fits (namedWord n A) x y

/-- Witnesses on the original integer Gaussian factors and the original four columns. -/
def AssignedClass (n : Fin 28) (p q r : ℕ) (x y : ℤ) := ∃ (a b c : G) (M : Rows) (h : Fin 24),
  normZ a=p ∧ normZ b=q ∧ normZ c=r ∧ Matches M a b c x y ∧ BalancedExtreme M ∧
  Blocks ![a^2,b,c] ∧
  signature (fun j => index (binaryMatrix M j))=signature (fun j => index (named n h j)) ∧
  Fits (namedWord n (reorder ![a^2,b,c] h)) x y

theorem AssignedClass.original {n p q r x y} (H : AssignedClass n p q r x y) :
    BalancedExtremeRealization p q r x y := by
  obtain ⟨a,b,c,M,_,ha,hb,hc,S,bi,_⟩ := H
  exact ⟨a,b,c,M,ha,hb,hc,S,bi⟩

theorem AssignedClass.realizes {n p q r x y} (H : AssignedClass n p q r x y) :
    RealizesClass n p q r x y := by
  obtain ⟨a,b,c,_,h,ha,hb,hc,_,_,B,_,F⟩ := H
  refine ⟨_,⟨h.val/4,by omega⟩,reordered_blocks B h,?_,F⟩
  have E : ∀ j, normZ ((![a^2,b,c] : Fin 3 → G) j)=(![(p:ℤ)^2,(q:ℤ),(r:ℤ)] : Fin 3 → ℤ) j := by
    intro j; fin_cases j <;> simp [normZ_pow,ha,hb,hc]
  exact fun i => (side_norm ..).trans (E _)

theorem grid_binary_assigned {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (bin : BalancedExtremeRealization p q r x y) : ∃ n, AssignedClass n p q r x y := by
  obtain ⟨a,b,c,M,ha,hb,hc,S,bi⟩ := bin
  have H := physical_split he hp hq hr pq pr qr prim distinct sq ha hb hc S bi
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  have odd {k : ℕ} (h : k.Prime) (d : k∣e) : k%2=1 := by
    have := primitive_center_prime_mod_four h d prim sq; omega
  have B := actual_blocks hp hq hr pq pr qr (odd hp pe) (odd hq qe) (odd hr re) ha hb hc
  obtain ⟨n,h,H',F⟩ := named_switch bi S H
  exact ⟨n,a,b,c,M,h,ha,hb,hc,S,bi,B,H',F⟩

theorem grid_binary_named {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (bin : BalancedExtremeRealization p q r x y) : ∃ n, RealizesClass n p q r x y := by
  obtain ⟨n,H⟩ := grid_binary_assigned he hp hq hr pq pr qr prim distinct sq bin
  exact ⟨n,H.realizes⟩

#print axioms grid_binary_assigned
#print axioms grid_binary_named
end ThreePrimeResidual.Physical.Binary
