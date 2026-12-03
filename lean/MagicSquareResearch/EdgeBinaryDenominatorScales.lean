import MagicSquareResearch.EdgeBinaryDenominator
import MagicSquareResearch.EdgePoleCenterGrid
import MagicSquareResearch.CenterDistinctSupport
import MagicSquareResearch.FourOffsetNumerators

/-! Scale invariance and the four-numerator consequence of the edge restriction. -/

namespace MagicSquareCenter.EdgeBinaryDenominator

open PhaseRelations ThreePrimeResidual GaussianWords GlobalQuartet

private theorem normalized_direction_of_scale {e d k : ℕ} {a b u v : ℤ} (he : 0 < e)
    (root : e = k*d) (offset : ∀ j, directions a b j = (k : ℤ)^2 * directions u v j)
    (j : Fin 4) :
    normalizedCorner e (directions a b j) = normalizedCorner d (directions u v j) := by
  have k0 : k ≠ 0 := by
    intro z
    simp [root, z] at he
  have kq : (k : ℚ) ≠ 0 := by exact_mod_cast k0
  rw [normalizedCorner, normalizedCorner, offset j, root]
  push_cast
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 kq)]

/-- Reduced denominators are invariant under the common scale. The split
support of the original root contains the support of the primitive root. -/
theorem overlap_and_split_support_of_edge {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (mod8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 5) :
    denominatorOverlap (offsetDens e a b) = 1 ∧ 4 ≤ (splitPrimeFactors e).toFinset.card := by
  obtain ⟨d,k,u,v,root,dp,inj,square,prim,scale⟩ := primitive_grid_factor he distinct sq
  have C : (e : ℤ)^2 = (k : ℤ)^2 * (d : ℤ)^2 := scale 1 1
  have A : a = (k : ℤ)^2 * u := by
    have H := scale 0 0
    change (e : ℤ)^2 + a = (k : ℤ)^2 * ((d : ℤ)^2 + u) at H
    linear_combination H - C
  have B : b = (k : ℤ)^2 * v := by
    have H := scale 0 2
    change (e : ℤ)^2 + b = (k : ℤ)^2 * ((d : ℤ)^2 + v) at H
    linear_combination H - C
  have offsets (l : Fin 4) : directions a b l = (k : ℤ)^2 * directions u v l := by
    fin_cases l <;> simp [directions, A, B] <;> ring
  have E : offsetDens e a b = offsetDens d u v :=
    funext fun l => congrArg Rat.den
      (normalized_direction_of_scale he (root.trans (Nat.mul_comm d k)) offsets l)
  rw [E] at den ⊢
  refine ⟨overlap_one_of_edge dp prim inj square edge den sf mod8, ?_⟩
  have support := split_support_of_primitive he (root ▸ dvd_mul_right d k)
    (show PrimitiveCenter d from ⟨u,v,dp,inj,square,prim⟩)
  exact (primitive_support_of_edge dp prim inj square edge den sf mod8).trans (Finset.card_le_card support)

/-- The primitive representative has full rank, so the four original phases
are independent modulo roots of unity of order dividing four at any scale. -/
theorem torsion_eq_bot_of_edge_all_scales {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (mod8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 5)
    (w : Fin 4 → G) (wn : ∀ l, (w l).norm.natAbs = e^2)
    (fit : ∀ l, |offset (w l)| = |directions a b l|) :
    torsionRelations w = ⊥ := by
  obtain ⟨d,k,u,v,z,root,dp,prim,inj,square,norm,fits,offsets,phase⟩ :=
    AllScalesPhase.primitive_words he distinct sq w wn fit
  have den' : offsetDens d u v j = n^2 :=
    (congrArg Rat.den (normalized_direction_of_scale he root offsets j)).symm.trans den
  obtain ⟨π,idx,unit,N,B,U,F,sub,_⟩ :=
    physical_word_phase_relations dp prim inj square z norm fits
  have cols (l) : |offset (columnWords π (fun i => d.factorization i) idx l)| = |directions u v l| := by
    rw [←abs_offset_unit_mul (U l), ←F, fits]
  have rank := (binary_rank_of_edge dp prim inj square edge den' sf mod8 π idx N B cols).2
  let M := valuationMatrix d idx
  have dim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = Module.finrank ℚ (Fin 4 → ℚ) at dim
  change M.rank = 4 at rank
  rw [rank,Module.finrank_pi,Fintype.card_fin] at dim
  have ker : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  change torsionRelations z ≤ LinearMap.ker M.mulVecLin at sub
  rw [ker] at sub
  have equal : torsionRelations w = torsionRelations z := by simp only [torsionRelations, phase]
  exact equal.trans (le_bot_iff.mp sub)

theorem den_of_24_25 {e : ℕ} {a b : ℤ} {j : Fin 4}
    (fixed : |normalizedCorner e (directions a b j)| = 24/25) :
    offsetDens e a b j = (5:ℕ)^2 := by
  have H := congrArg Rat.den fixed
  rw [Rat.den_abs_eq_den] at H
  exact H.trans (by decide +kernel)

private theorem five_mod_eight (p : ℕ) (hp : p.Prime) (pd : p ∣ 5) : p % 8 = 5 := by
  have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp pd
  simp [eq]

/-- At the specific 24/25 edge the primitive center contains one factor 5,
and the integral edge displacement is ±24 times the remaining square. -/
theorem primitive_24_25_shape {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (fixed : |normalizedCorner e (directions a b j)| = 24/25) :
    ∃ f : ℕ, e = 5*f ∧ ¬ 5 ∣ f ∧
      (directions a b j = 24*(f : ℤ)^2 ∨ directions a b j = -(24*(f : ℤ)^2)) := by
  have prime : Nat.Prime 5 := by decide
  have dep := (depth_one_of_edge_denominator he prim distinct sq edge (den_of_24_25 fixed)
    prime.squarefree prime (dvd_refl 5) (by decide)).1
  have pe : 5 ∣ e := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at dep
    omega
  obtain ⟨f,rfl⟩ := pe
  have fp : 0 < f := by omega
  refine ⟨f,rfl,?_,?_⟩
  · intro f5
    have v := prime.factorization_pos_of_dvd fp.ne' f5
    rw [Nat.factorization_mul (by decide : (5:ℕ) ≠ 0) fp.ne', Finsupp.add_apply,
      prime.factorization_self] at dep
    omega
  · have scale := EdgePole.scaled_edge fp (directions a b j)
    have nz : (f : ℚ)^2 ≠ 0 := by positivity
    rcases (abs_eq (by norm_num : (0:ℚ) ≤ 24/25)).mp fixed with plus | minus
    · have value : normalizedCorner f (directions a b j) = 24 := by
        rw [←scale, plus]
        norm_num
      left
      exact_mod_cast (div_eq_iff nz).mp value
    · have value : normalizedCorner f (directions a b j) = -24 := by
        rw [←scale, minus]
        norm_num
      right
      have eq := (div_eq_iff nz).mp value
      exact_mod_cast (show (directions a b j : ℚ) = -(24*(f : ℚ)^2) by
        simpa [neg_mul] using eq)

/-- The 24/25 edge forces overlap one and four distinct split primes at every scale. -/
theorem overlap_and_split_support_of_24_25_edge {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3)
    (fixed : |normalizedCorner e (directions a b j)| = 24/25) :
    denominatorOverlap (offsetDens e a b) = 1 ∧ 4 ≤ (splitPrimeFactors e).toFinset.card :=
  overlap_and_split_support_of_edge he distinct sq edge (den_of_24_25 fixed)
    (by exact (by decide : Nat.Prime 5).squarefree) five_mod_eight

/-- A 24/25 edge is excluded at every scale with at most three distinct split primes. -/
theorem not_24_25_edge_of_three_split_primes {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (small : (splitPrimeFactors e).toFinset.card ≤ 3) {j : Fin 4} (edge : j = 2 ∨ j = 3) :
    |normalizedCorner e (directions a b j)| ≠ 24/25 := by
  intro fixed
  have support := (overlap_and_split_support_of_24_25_edge he distinct sq edge fixed).2
  omega

theorem four_offset_large_prime_of_three_split_primes {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (small : (splitPrimeFactors e).toFinset.card ≤ 3) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ |normalizedCorner e (directions a b j)|.num.natAbs := by
  apply MagicSquareCorner.four_offset_large_prime_of_edge_exclusion he distinct sq _ j
  rintro (plus | minus)
  · exact not_24_25_edge_of_three_split_primes he distinct sq small (Or.inl (rfl : (2:Fin 4) = 2))
      (by simpa [normalizedCorner, directions, add_div] using plus)
  · exact not_24_25_edge_of_three_split_primes he distinct sq small (Or.inr (rfl : (3:Fin 4) = 3))
      (by simpa [normalizedCorner, directions, sub_div] using minus)

/-- The four-numerator conclusion directly from the eight lines of the
original grid at its given center, including nonprimitive scales. -/
theorem four_offset_large_prime_of_lines {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (small : (splitPrimeFactors e).toFinset.card ≤ 3) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      p ∣ |normalizedCorner e (directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j)|.num.natAbs := by
  obtain ⟨he, eq⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  exact four_offset_large_prime_of_three_split_primes he (eq ▸ distinct) (eq ▸ sq) small j

#print axioms overlap_and_split_support_of_edge
#print axioms torsion_eq_bot_of_edge_all_scales
#print axioms den_of_24_25
#print axioms primitive_24_25_shape
#print axioms overlap_and_split_support_of_24_25_edge
#print axioms not_24_25_edge_of_three_split_primes
#print axioms four_offset_large_prime_of_three_split_primes
#print axioms four_offset_large_prime_of_lines

end MagicSquareCenter.EdgeBinaryDenominator
