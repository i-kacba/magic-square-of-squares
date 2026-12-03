import MagicSquareResearch.ThreePrimeBinaryPhysical

/-! Incidence for three prime-power blocks on the four actual opposite pairs. -/
namespace ThreePrimeResidual.Physical.Binary.ThreeBlock
open MagicSquareCenter MagicSquares.Witness

structure Powers (e : ℕ) (p k : Fin 3 → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  different : Function.Injective p
  positive : ∀ i, 0 < k i
  center : e = p 0 ^ k 0 * p 1 ^ k 1 * p 2 ^ k 2

theorem Powers.center_pos {e p k} (H : Powers e p k) : 0 < e := by
  rw [H.center]
  exact mul_pos (mul_pos (pow_pos (H.prime 0).pos _) (pow_pos (H.prime 1).pos _))
    (pow_pos (H.prime 2).pos _)

theorem Powers.dvd_center {e p k} (H : Powers e p k) (i : Fin 3) : p i ∣ e := by
  have powD (j) := dvd_pow_self (p j) (H.positive j).ne'
  rw [H.center]
  fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (powD 0) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (powD 1) _) _
  · exact dvd_mul_of_dvd_right (powD 2) _

private theorem small {e p k} (H : Powers e p k) : e.primeFactors.card ≤ 3 := by
  have h (i) := pow_ne_zero (k i) (H.prime i).ne_zero
  have fact (i) : (p i ^ k i).primeFactors = {p i} := by
    rw [Nat.primeFactors_pow _ (H.positive i).ne', (H.prime i).primeFactors]
  rw [H.center, Nat.primeFactors_mul (mul_ne_zero (h 0) (h 1)) (h 2),
    Nat.primeFactors_mul (h 0) (h 1), fact, fact, fact]
  calc _ ≤ (({p 0} : Finset ℕ).card + ({p 1} : Finset ℕ).card) + ({p 2} : Finset ℕ).card :=
             (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
       _ = 3 := by simp

/-- The order is corner, corner, edge, edge as in the actual square. -/
def Aligned (A : Fin 3 → G) (M : Matrix3) (x y : ℤ) := ∀ j,
  |offset (value A (M j))| = |directions x y j|

private theorem at_balanced {A : Fin 3 → G} {v : Vector} (i : Fin 3) (h : v i = 1) :
    ((normZ (A i) : ℤ) : G) ∣ value A v := by
  have D : ((normZ (A i) : ℤ) : G) ∣ part (A i) (v i) := by
    rw [h, normZ_eq, Zsqrtd.norm_eq_mul_conj]
    exact dvd_refl _
  unfold value
  fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left D _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right D _) _
  · exact dvd_mul_of_dvd_right D _

theorem single_star {e p k} (H : Powers e p k) {A : Fin 3 → G}
    (N : ∀ i, normZ (A i) = (p i : ℤ) ^ k i) {M : Matrix3} {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    (S : Aligned A M x y) (i : Fin 3) : AtMostOne (fun j => M j i = 1) := by
  have divDir (j) (h : M j i = 1) : (p i : ℤ) ∣ directions x y j := by
    have d := at_balanced i h (A:=A)
    rw [N,Int.cast_pow,Int.cast_natCast] at d
    have D := FullPrime.rational_square_divides_offset ((dvd_pow_self _ (H.positive i).ne').trans d)
    have E := (dvd_pow_self (p i : ℤ) (by decide : 2 ≠ 0)).trans D
    rcases abs_eq_abs.mp (S j).symm with a|a <;> rw [a]
    · exact E
    · exact dvd_neg.mpr E
  have split := primitive_center_prime_mod_four (H.prime i) (H.dvd_center i) prim sq
  intro l j a b
  by_contra ne
  exact no_two_directions (H.prime i) (by omega) ne
    (primitive_center_prime_not_dvd_both_offsets prim (H.prime i) (H.dvd_center i))
    ⟨divDir l a,divDir j b⟩

/-- If all indices were extreme, the square of each word would be primitive.
The exceptional direction supplied by the three-prime support contradicts this. -/
theorem has_balanced {e p k} (H : Powers e p k) {A : Fin 3 → G} (B : Blocks A)
    (N : ∀ i, normZ (A i) = (p i : ℤ) ^ k i) {M : Matrix3} {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) (S : Aligned A M x y) :
    ∃ j i, M j i = 1 := by
  obtain ⟨s,sm,j,d,_⟩ := GlobalQuartet.primitive_small_support_exception H.center_pos distinct sq prim (small H)
  obtain ⟨hs,se,_⟩ := Nat.mem_primeFactors.mp sm
  by_contra! ext
  let w := value A (M j)
  have W : normZ w = (total A)^2 := value_norm ..
  have t : total A = (e:ℤ) := by simp only [total,N,H.center,Nat.cast_mul,Nat.cast_pow]
  have od : Odd (normZ w) := W ▸ (((B.odd 0).mul (B.odd 1)).mul (B.odd 2)).pow
  have prim2 := EFEComposite.primitive_pow (extreme_primitive B (ext j)) od 2
  have im : (s:ℤ) ∣ (w^2).im := by
    rcases abs_eq_abs.mp (S j) with a|a <;> change (s:ℤ) ∣ offset (value A (M j)) <;> rw [a]
    · exact d
    · exact dvd_neg.mpr d
  have divN : (s:ℤ) ∣ normZ (w^2) := by
    rw [normZ_pow,W,t]
    exact ((Int.natCast_dvd_natCast.mpr se).trans (dvd_pow_self _ (by decide : 2≠0))).trans
      (dvd_pow_self _ (by decide : 2≠0))
  have re : (s:ℤ) ∣ (w^2).re := by
    apply (Nat.prime_iff_prime_int.mp hs).dvd_of_dvd_pow (n:=2)
    simpa [normZ] using dvd_sub divN (im.trans (dvd_pow_self _ (by decide : 2≠0)))
  exact hs.not_dvd_one (prim2.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp re) (Int.natCast_dvd.mp im))

#print axioms single_star
#print axioms has_balanced
end ThreePrimeResidual.Physical.Binary.ThreeBlock
