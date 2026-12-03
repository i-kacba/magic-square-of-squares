import MagicSquareResearch.FourPrimeSquarefreeWords
import MagicSquareResearch.FourPrimeSquarefreeHeight

/-! Triple and four-column height filters on the four-prime signature. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

def oriented (b : Bool) (v : Col) : Col := if b then v else fun i => complement (v i)
def exponent (s : Bool) (d : Digit) : ℕ := if s then d.val else 2-d.val

private theorem factor (z : G) (s : Bool) (d : Digit) (n : ℕ) (h : n≤exponent s d) :
    (side s z)^n ∣ part z d := by
  have E : part z d=z^d.val*(star z)^(2-d.val) := by fin_cases d <;> simp [part]
  rw [E]
  cases s
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

private theorem column_dvd {a : Fin 4 → G} {v : Col} {b : Bool} {s : Fin 4 → Bool} {n : Fin 4 → ℕ}
    (h : ∀ i, n i≤exponent (s i) (oriented b v i)) :
    let g := ∏ i, (side (s i) (a i))^n i
    g ∣ word a v ∨ g ∣ star (word a v) := by
  have key : (∏ i, (side (s i) (a i))^n i) ∣ word a (oriented b v) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => factor _ _ _ _ (h i))
  cases b
  · exact Or.inr (by simpa only [oriented,Bool.false_eq_true,if_false,flip_word] using key)
  · exact Or.inl key

private theorem norm_monomial {p a} (A : Factors p a) (s : Fin 4 → Bool) (n : Fin 4 → ℕ) :
    normZ (∏ i, (side (s i) (a i))^n i) = ∏ i, (p i:ℤ)^n i := by
  simp only [Fin.prod_univ_four,normZ_mul,normZ_pow,side_norm,A.norm]

private theorem odd_product {p a} (A : Factors p a) (n : Fin 4 → ℕ) : Odd (∏ i, (p i:ℤ)^n i) := by
  have O (i) : Odd (p i:ℤ) := by exact_mod_cast Nat.odd_iff.mpr (A.odd i)
  rw [Fin.prod_univ_four]
  exact ((((O 0).pow).mul (O 1).pow).mul (O 2).pow).mul (O 3).pow

/-- All four oriented words constrain the common primitive monomial. -/
theorem four_content {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (flip s : Fin 4 → Bool) (n : Fin 4 → ℕ)
    (h : ∀ j i, n i≤exponent (s i) (oriented (flip j) (M j) i)) : (∏ i, (p i:ℤ)^n i) < e := by
  have O : Odd (e:ℤ) := by simpa [H.center] using odd_product A (fun _ => 1)
  have D := four_word_bound (monomial_primitive H A s n)
    (by simpa only [norm_monomial A] using odd_product A n) H.pos O
    (fun j => word_norm H A (M j)) S distinct (fun j => column_dvd (h j))
  rwa [norm_monomial A] at D

set_option maxHeartbeats 800000 in
/-- Deleting a corner gives coefficient 2, deleting an edge gives 3. -/
theorem triple_content {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (o : Fin 4)
    (flip : Fin 3 → Bool) (s : Fin 4 → Bool) (n : Fin 4 → ℕ)
    (h : ∀ t i, n i≤exponent (s i) (oriented (flip t) (M (retained o t)) i)) :
    (∏ i, (p i:ℤ)^n i)^2 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
  have O : Odd (e:ℤ) := by simpa [H.center] using odd_product A (fun _ => 1)
  have L := layout_common_factor (monomial_primitive H A s n)
    (by simpa only [norm_monomial A] using odd_product A n) (sq_pos_of_pos (by exact_mod_cast H.pos))
    O.pow (fun j => word_norm H A (M j)) (MagicNumbers.magnitudes_of_fits distinct S.fits).1
    (MagicNumbers.layout_of_fits S.fits) o (fun t => column_dvd (h t))
  rwa [norm_monomial A] at L

/-- No common orientation can include all four rows at each column, even
if several rows are balanced in the same column. -/
theorem four_frustrated {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (flip s : Fin 4 → Bool) :
    ¬∀ j i, 1≤exponent (s i) (oriented (flip j) (M j) i) := by
  intro h
  have lt := four_content H A S distinct flip s (fun _ => 1) h
  simp [H.center] at lt

/-- The product of any subset of full rows with a common column orientation
is strictly smaller than the product of the complementary primes. -/
theorem aligned_full_rows {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (flip s : Fin 4 → Bool) (T : Finset (Fin 4))
    (h : ∀ j i, i∈T → 2≤exponent (s i) (oriented (flip j) (M j) i)) :
    (∏ i ∈ T, (p i:ℤ))^2 < e := by
  have lt := four_content H A S distinct flip s (fun i => if i∈T then 2 else 0)
    (fun j i => by split_ifs with m; exact h j i m; exact Nat.zero_le _)
  simpa [Finset.prod_ite,←Finset.prod_pow] using lt

#print axioms four_content
#print axioms triple_content
#print axioms four_frustrated
#print axioms aligned_full_rows
end ThreePrimeResidual.Physical.Binary.FourPrime
