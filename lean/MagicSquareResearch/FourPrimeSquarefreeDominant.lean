import MagicSquareResearch.FourPrimeSquarefreeContent
import MagicSquareResearch.FourPrimeSquarefreeIncidence

/-! A dominant center prime forces an exceptional direction. A larger one forces an edge. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

private theorem orient_extreme (v : Col) (i : Fin 4) (ne : v i≠1) :
    2≤exponent true (oriented (decide (v i=2)) v i) := by
  by_cases eq : v i=2
  · simp [eq,oriented,exponent]
  · have z : v i=0 := (by decide : ∀ t : Digit, t≠1 → t≠2 → t=0) _ ne eq
    simp [z,oriented,complement,exponent]

theorem large_forces_star {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (i : Fin 4) (large : e≤(p i)^2) :
    ∃ j, M j i=1 := by
  by_contra! empty
  have K := aligned_full_rows H A S distinct (fun j => decide (M j i=2)) (fun _ => true) {i}
    (by intro j l hl; have := Finset.mem_singleton.mp hl; subst l
        exact orient_extreme (M j) i (empty j))
  simp only [Finset.prod_singleton] at K
  exact K.not_ge (by exact_mod_cast large)

theorem star_height {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {i o : Fin 4} (starred : M o i=1) :
    (p i:ℤ)^4 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
  have away : ∀ o t, retained o t≠o := by decide
  have full (t) : M (retained o t) i≠1 := fun h =>
    away o t (unique_in_row H A prim S i (retained o t) o h starred)
  let flip := fun t => decide (M (retained o t) i=2)
  have bound := triple_content H A S distinct o flip (fun _ => true) (fun l => if l=i then 2 else 0)
    (by intro t l; by_cases eq : l=i
        · subst l
          simpa [flip] using orient_extreme (M (retained o t)) i (full t)
        · simp [eq])
  have prod : (∏ l, (p l:ℤ)^(if l=i then 2 else 0 : ℕ)) = (p i:ℤ)^2 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ ne; simp [ne]
    · simp
  simpa only [prod,←pow_mul,Nat.reduceMul] using bound

/-- A row of size p^4 ≥ 2e² has its unique star on an edge. In particular
this prime is 1 modulo 8. -/
theorem very_large_edge {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j)) (i : Fin 4) (large : 2*e^2≤(p i)^4) :
    (M 2 i=1 ∨ M 3 i=1) ∧ p i%8=1 := by
  have lower : e≤(p i)^2 := by
    by_contra! lt
    have : (p i)^4 < e^2 := by simpa only [←pow_mul,Nat.reduceMul] using Nat.pow_lt_pow_left lt (by decide : 2≠0)
    omega
  obtain ⟨o,starred⟩ := large_forces_star H A S distinct i lower
  have cap := star_height H A S prim distinct starred
  have edge : ¬o.val<2 := by
    intro corner
    rw [if_pos corner] at cap
    exact cap.not_ge (by exact_mod_cast large)
  have index : o=2 ∨ o=3 := by omega
  have ed : M 2 i=1 ∨ M 3 i=1 := index.elim (fun h => Or.inl (h ▸ starred)) (fun h => Or.inr (h ▸ starred))
  exact ⟨ed,primitive_center_edge_prime_mod_eight (H.prime i) (H.dvd i) prim sq
    (ed.imp ((balanced_iff H A S i 2).mp) ((balanced_iff H A S i 3).mp))⟩

/-- On an actual primitive square, every prime divisor p of the squarefree
four-prime center root with p ≡ 5 mod 8 obeys p^4 < 2 e². -/
theorem five_mod_eight_bound {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s)
    (prim : Primitive g) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    {e : ℕ} {p : Fin 4 → ℕ} (center : g 1 1=(e:ℤ)^2) (H : Support e p) (i : Fin 4) (res : p i%8=5) :
    (p i)^4 < 2*e^2 := by
  have board := ((lines_iff g s).mp lines).2
  rw [center] at board
  obtain ⟨a,M,A,S⟩ := grid_words H (board ▸ prim) (board ▸ sq)
  by_contra! large
  have := (very_large_edge H A S (board ▸ prim) (board ▸ distinct) (board ▸ sq) i large).2
  omega

#print axioms large_forces_star
#print axioms star_height
#print axioms very_large_edge
#print axioms five_mod_eight_bound
end ThreePrimeResidual.Physical.Binary.FourPrime
