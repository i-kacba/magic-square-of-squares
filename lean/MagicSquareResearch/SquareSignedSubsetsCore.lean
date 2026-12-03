import MagicSquareResearch.CornerEdgePhysical
import MagicSquareResearch.EdgeEdgeCharacterGrid

/-! All nonempty masked products of the four physical phases avoid real torsion. -/
namespace SquareSignedSubsets

open MagicSquareCenter ThreePrimeResidual GlobalQuartet
open scoped BigOperators

private theorem abs_im_of_projects {z : ℂˣ} {a : ℚ} (p : Projects z a) :
    |(z : ℂ).im| = (|a| : ℝ) := by
  obtain ⟨x, _, h | h⟩ := p <;> simp only [h, phase_im, Complex.neg_im, abs_neg]

private theorem single_excluded {z : ℂˣ} {a : ℚ} (p : Projects z a) (a0 : a ≠ 0) :
    z ≠ 1 ∧ z ≠ -1 := by
  have P := abs_im_of_projects p
  constructor <;> intro H <;> apply a0 <;> apply abs_eq_zero.mp
  all_goals
    have Z : (|a| : ℝ) = 0 := by simpa [H] using P.symm
    exact_mod_cast Z

private theorem pair_excluded {u v : ℂˣ} {a b : ℚ}
    (p : Projects u a) (q : Projects v b) (different : |a| ≠ |b|) :
    u*v ≠ 1 ∧ u*v ≠ -1 := by
  have noOne {U : ℂˣ} (P : Projects U a) : U*v ≠ 1 := by
    intro E
    have same : U = v⁻¹ := by
      calc U = (U*v)*v⁻¹ := by group
        _ = _ := by rw [E, one_mul]
    have eq := (abs_im_of_projects P).symm.trans
      (same ▸ abs_im_of_projects (inverse_projects q))
    apply different
    exact_mod_cast eq
  refine ⟨noOne p, ?_⟩
  intro H
  exact noOne (negative_projects p) (by simp [H])

private theorem root_positive {e : ℕ} {a b : ℤ}
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : 0 < e := by
  by_contra! h
  have E : e = 0 := by omega
  have H := (square 1 1).1
  norm_num [E, grid] at H

/-- All four Gaussian words exist for every grid of positive squares. -/
theorem exact_grid_words {e : ℕ} {a b : ℤ}
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ∃ w : Fin 4 → GaussianInt, (∀ j, (w j).norm.natAbs = e^2) ∧
      ∀ j, offset (w j) = directions a b j := by
  have pair (j : Fin 4) : ∃ w : GaussianInt, w.norm.natAbs=e^2 ∧ offset w=directions a b j := by
    obtain ⟨⟨_,u,hu⟩,⟨_,v,hv⟩⟩ := PrimeSlopes.integer_grid_pair square j
    obtain ⟨w,W,H⟩ := square_pair_integer hu.symm hv.symm
    exact ⟨w,W,by simpa only [offset, pow_two] using H⟩
  choose w norm fit using pair
  exact ⟨w,norm,fit⟩

private theorem grid_direction_magnitudes {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (∀ j, directions a b j ≠ 0) ∧ Function.Injective (fun j => |directions a b j|) := by
  obtain ⟨w,_,fit⟩ := exact_grid_words square
  have F : Physical.Fits w a b :=
    ⟨Or.inl ⟨congrArg abs (fit 0),congrArg abs (fit 1)⟩,
      Or.inl ⟨congrArg abs (fit 2),congrArg abs (fit 3)⟩⟩
  simpa only [fit] using MagicNumbers.magnitudes_of_fits distinct F

def maskedProduct (z : Fin 4 → ℂˣ) (mask sign : Fin 4 → Bool) : ℂˣ :=
  ∏ j, if mask j then (if sign j then z j else (z j)⁻¹) else 1

private theorem zpow_sign (z : ℂˣ) (s : Bool) :
    z^signInt s = (if s then z else z⁻¹) := by
  cases s <;> simp [signInt]

/-- Every nonempty support and every inversion mask is covered. -/
theorem grid_masked_product_excluded {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2))
    (mask sign : Fin 4 → Bool) (active : ∃ j, mask j = true) :
    maskedProduct z mask sign ≠ 1 ∧ maskedProduct z mask sign ≠ -1 := by
  obtain ⟨nonzero, separated⟩ := grid_direction_magnitudes distinct square
  let den := (e:ℚ)^2
  have den0 : den ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (root_positive square).ne')
  let A := (a:ℚ)/den
  let B := (b:ℚ)/den
  let d : Fin 4 → ℚ := ![A,B,A+B,A-B]
  have direction (j : Fin 4) : (directions a b j:ℚ)/den = d j := by
    fin_cases j <;> simp [A,B,d,directions,add_div,sub_div]
  have nz (j : Fin 4) : d j ≠ 0 := by
    rw [← direction]
    exact div_ne_zero (by exact_mod_cast nonzero j) den0
  have inj : Function.Injective (fun j => |d j|) := by
    intro i j h
    change |d i| = |d j| at h
    rw [← direction, ← direction, abs_div, abs_div] at h
    apply separated
    exact_mod_cast (div_left_inj' (abs_ne_zero.mpr den0)).mp h
  have P (j : Fin 4) : Projects (z j) (d j) := by
    rw [← direction]
    exact p j
  let f (j : Fin 4) := if sign j then z j else (z j)⁻¹
  have Q (j : Fin 4) : Projects (f j) (d j) := by
    dsimp only [f]
    split <;> first | exact P j | exact inverse_projects (P j)
  have one (j : Fin 4) := single_excluded (Q j) (nz j)
  have two {i j : Fin 4} (ne : i ≠ j) := pair_excluded (Q i) (Q j) (fun h => ne (inj h))
  have C2 : f 0*f 1*f 2 ≠ 1 ∧ f 0*f 1*f 2 ≠ -1 := by
    have H := projected_corner_edge (a:=A) (b:=B) P nz false (sign 0) (sign 1) (sign 2)
    simpa [Fin.prod_univ_four, cornerEdgeExponents, zpow_sign, f] using H
  have C3 : f 0*f 1*f 3 ≠ 1 ∧ f 0*f 1*f 3 ≠ -1 := by
    have H := projected_corner_edge (a:=A) (b:=B) P nz true (sign 0) (sign 1) (sign 3)
    simpa [Fin.prod_univ_four, cornerEdgeExponents, zpow_sign, f] using H
  have E0 : f 0*f 2*f 3 ≠ 1 ∧ f 0*f 2*f 3 ≠ -1 := by
    have H := grid_signed_edge_edge_corner_product distinct square p false false sign
    change f 2*f 3*f 0 ≠ 1 ∧ f 2*f 3*f 0 ≠ -1 at H
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H
  have E1 : f 1*f 2*f 3 ≠ 1 ∧ f 1*f 2*f 3 ≠ -1 := by
    have H := grid_signed_edge_edge_corner_product distinct square p false true sign
    change f 2*f 3*f 1 ≠ 1 ∧ f 2*f 3*f 1 ≠ -1 at H
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H
  have Four : f 0*f 1*f 2*f 3 ≠ 1 ∧ f 0*f 1*f 2*f 3 ≠ -1 := by
    have A0 : A ≠ 0 := nz 0
    have B0 : B ≠ 0 := nz 1
    have AB : A ≠ B := fun h => nz 3 (by change A-B=0; rw [h,sub_self])
    have AB' : A ≠ -B := fun h => nz 2 (by change A+B=0; rw [h,neg_add_cancel])
    have H := signed_character_excluded A0 B0 AB AB' P sign
    change (∏ j, f j) ≠ 1 ∧ (∏ j, f j) ≠ -1 at H
    simpa only [Fin.prod_univ_four] using H
  change (∏ j, if mask j then f j else 1) ≠ 1 ∧ (∏ j, if mask j then f j else 1) ≠ -1
  simp only [Fin.prod_univ_four]
  cases h0 : mask 0 <;> cases h1 : mask 1 <;> cases h2 : mask 2 <;> cases h3 : mask 3 <;>
    simp only [Bool.false_eq_true,if_false,if_true,one_mul,mul_one]
  · obtain ⟨j,h⟩ := active
    fin_cases j <;> simp_all
  · exact one 3
  · exact one 2
  · exact two (i:=2) (j:=3) (by decide)
  · exact one 1
  · exact two (i:=1) (j:=3) (by decide)
  · exact two (i:=1) (j:=2) (by decide)
  · exact E1
  · exact one 0
  · exact two (i:=0) (j:=3) (by decide)
  · exact two (i:=0) (j:=2) (by decide)
  · exact E0
  · exact two (i:=0) (j:=1) (by decide)
  · exact C3
  · exact C2
  · exact Four

/-- Every nonzero character with exponents in {-1,0,1} is excluded. -/
theorem grid_signed_product_excluded {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2))
    (n : Fin 4 → ℤ) (small : ∀ j, |n j| ≤ 1) (nonzero : n ≠ 0) :
    (∏ j, z j ^ n j) ≠ 1 ∧ (∏ j, z j ^ n j) ≠ -1 := by
  let mask : Fin 4 → Bool := fun j => decide (n j ≠ 0)
  let sign : Fin 4 → Bool := fun j => decide (n j = 1)
  have active : ∃ j, mask j = true := by
    by_contra! h
    apply nonzero
    funext j
    simpa [mask] using h j
  have eq : (∏ j, z j ^ n j) = maskedProduct z mask sign := by
    unfold maskedProduct
    apply Finset.prod_congr rfl
    intro j _
    rcases Int.abs_le_one_iff.mp (small j) with H|H|H <;> simp [mask, sign, H]
  rw [eq]
  exact grid_masked_product_excluded distinct square p mask sign active

#print axioms exact_grid_words
#print axioms grid_masked_product_excluded
#print axioms grid_signed_product_excluded

end SquareSignedSubsets
