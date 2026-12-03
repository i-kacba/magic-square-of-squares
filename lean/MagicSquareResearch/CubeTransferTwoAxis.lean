import Mathlib

/-! Two finite steps showing that the two-axis surface `T ⊂ E⁶` lies in no proper coset.

* `divisor_parity`: a product of row radicands `∏ⱼ Lᵢⱼ` (exponents `uᵢ`) and column radicands
  `t⁻³ ∏ᵢ Lᵢⱼ` (exponents `vⱼ`) that is a square has even order along each line `Lᵢⱼ = 0`
  and along `t = 0`; these parities force all six exponents to vanish.
* `sign_change`: if a relation `∑ αₖ • Pₖ = q` survives the automorphism that negates only
  `Pᵢ`, then `2 • (αᵢ • Pᵢ) = 0`.

The function-field orders, the Galois group of the 64-fold cover and the passage from a
torsion multiple to `αᵢ = 0` are written arguments. -/

namespace MagicSquareCubeTransfer

/-- Orders modulo two along the nine lines `Lᵢⱼ = 0` and along `t = 0`. -/
theorem divisor_parity (u v : Fin 3 → ZMod 2) (h : ∀ i j, u i + v j = 0)
    (ht : 3 * (v 0 + v 1 + v 2) = 0) : u = 0 ∧ v = 0 := by
  have key : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have key3 : ∀ x : ZMod 2, 3 * (x + x + x) = 0 → x = 0 := by decide
  have e (i j : Fin 3) : u i = v j := key _ _ (h i j)
  have hv (j : Fin 3) : v j = v 0 := (e 0 j).symm.trans (e 0 0)
  rw [hv 1, hv 2] at ht
  have v0 := key3 _ ht
  exact ⟨funext fun i => (e i 0).trans v0, funext fun j => (hv j).trans v0⟩

/-- A relation on all of `T` is preserved by the single sign change `Pᵢ ↦ −Pᵢ`. -/
theorem sign_change {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (α : Fin 6 → R) (P : Fin 6 → M) (q : M) (i : Fin 6)
    (h : ∑ k, α k • P k = q)
    (h' : ∑ k, α k • (if k = i then -P k else P k) = q) :
    α i • P i + α i • P i = 0 := by
  have hs : ∑ k, α k • P k = α i • P i + ∑ k ∈ Finset.univ.erase i, α k • P k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hs' : ∑ k, α k • (if k = i then -P k else P k) =
      -(α i • P i) + ∑ k ∈ Finset.univ.erase i, α k • P k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hs] at h
  rw [hs'] at h'
  calc α i • P i + α i • P i
      = (α i • P i + ∑ k ∈ Finset.univ.erase i, α k • P k) -
        (-(α i • P i) + ∑ k ∈ Finset.univ.erase i, α k • P k) := by abel
    _ = q - q := by rw [h, h']
    _ = 0 := sub_self q

#print axioms divisor_parity
#print axioms sign_change

end MagicSquareCubeTransfer
