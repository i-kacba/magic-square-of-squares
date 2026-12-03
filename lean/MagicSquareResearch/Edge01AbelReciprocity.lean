import MagicSquareResearch.Edge01AbelActualLog

/-! Reduction of the exact 43-adic Abel identities to global reciprocity for the finite logarithms. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Annular
open MagicSquareCenter.MixedAbelBoundary (logPartial)
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43
local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra

/-- Coefficient of T⁻¹ in the product of the actual finite logarithm and
the integral coefficient series of a holomorphic form. -/
def annularResidue {r : Radius} (rs : r.val<1) (W : Edge01Abel.Series) (L : Annular.Series r) : K :=
  (integral rs W*L).coeff (-1)

theorem annularResidue_eq {r : Radius} (rs : r.val<1) (W : Edge01Abel.Series) (L : Annular.Series r) :
    annularResidue rs W L =
      ∑' n : ℕ, ((PowerSeries.coeff (R:=O) n W:O):K)*L.coeff (-((n:ℤ)+1)) := by
  let t (i : ℤ) := up (W.map PadicInt.Coe.ringHom) i * L.coeff (-1-i)
  have sup : Function.support t ⊆ Set.range (fun n : ℕ => (n:ℤ)) := by
    intro i hi
    by_cases h : 0 ≤ i
    · exact ⟨i.toNat,Int.toNat_of_nonneg h⟩
    · exact False.elim (hi (by simp [t,up_neg _ (by omega : i<0)]))
  rw [annularResidue,mul_coeff,show (integral rs W).coeff=_ from funext (integral_coeff rs W)]
  change (∑' i,t i)=_
  rw [←(show Function.Injective (fun n : ℕ => (n:ℤ)) from Nat.cast_injective).tsum_eq sup]
  apply tsum_congr
  intro n
  simp only [t,up_nat,PowerSeries.coeff_map,show (-1:ℤ)-(n:ℤ)=-((n:ℤ)+1) by omega]
  rfl

/-- The outstanding reciprocity at 43 for the actual rational finite logarithm.
Both series represent restrictions of the same polynomial in the same
normalized principal function. Only their two residue sums are required. -/
def FiniteResidueSum43 (A : ExactAnchor43) : Prop :=
  ∀ (x y : ℚ), ∀ h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x, ∀ yn : y≠0,
  ∀ (r s : O), (r:K)=(x:K) → (s:K)=(y:K) → reduce43 r=1 → reduce43 s=3 →
  ∀ (m k : ℤ) (f : FunctionFieldˣ),
    A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m →
  ∀ (c : Kˣ) (z : Affine),
    let den := A.denominator x m k
    (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den →
    let g₀ := normalizedDisk A.ordinary.finiteDisk z den c
    let g₁ := normalizedDisk A.branch.finiteDisk z den c
    ∀ (P : LogInputs g₀ (ordPoles A (r-1) m k)) (Q : LogInputs g₁ (ramPoles A k))
      (j : ℕ) (L₀ : Annular.Series ⟨P.annulus.radius,P.annulus.radius_pos⟩)
      (L₁ : Annular.Series ⟨Q.annulus.radius,Q.annulus.radius_pos⟩),
      Rep P.annulus.radius_lt_one (aeval (g₀-1) (logPartial j)) L₀ →
      Rep Q.annulus.radius_lt_one (aeval (g₁-1) (logPartial j)) L₁ →
        annularResidue P.annulus.radius_lt_one A.ordinary.A L₀+
          annularResidue Q.annulus.radius_lt_one A.branch.A L₁=0 ∧
        annularResidue P.annulus.radius_lt_one A.ordinary.B L₀+
          annularResidue Q.annulus.radius_lt_one A.branch.B L₁=0

theorem principal_abel_of_finite_residue_sum (A : ExactAnchor43) (global : FiniteResidueSum43 A) :
    PrincipalAbel43 A.ideal A.ordinary A.L₀ A.L₁ := by
  apply principal_abel_of_trace_matching A
  intro x y h yn r s rx sy rr rs m k f rel c z den repr P Q
  obtain ⟨L,HL,DL⟩ := actual_finite_log P
  obtain ⟨M,HM,DM⟩ := actual_finite_log Q
  refine ⟨⟨fun j n => (L j).coeff (-((n:ℤ)+1)),fun j n => (M j).coeff (-((n:ℤ)+1)),
    DL,DM,?_,?_⟩⟩
  · intro j
    have H := (global x y h yn r s rx sy rr rs m k f rel c z repr P Q j (L j) (M j) (HL j) (HM j)).1
    simpa only [annularResidue_eq,diskResidue] using H
  · intro j
    have H := (global x y h yn r s rx sy rr rs m k f rel c z repr P Q j (L j) (M j) (HL j) (HM j)).2
    simpa only [annularResidue_eq,diskResidue] using H

/-- The physical edge uses reciprocity and the affine rank identification independently. -/
theorem edge_collision_of_exact_anchor_residue_sum {r s : ℕ} (dim : r+2+s=5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s)
    (rank_identification : Module.rank ℤ DivisorClass ≤ (r : Cardinal))
    (global : FiniteResidueSum43 exactAnchor43)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 :=
  edge_collision_of_exact_anchor_abel dim hRank hSha rank_identification
    (principal_abel_of_finite_residue_sum exactAnchor43 global) hl hu hs

#print axioms annularResidue_eq
#print axioms principal_abel_of_finite_residue_sum
#print axioms edge_collision_of_exact_anchor_residue_sum

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
