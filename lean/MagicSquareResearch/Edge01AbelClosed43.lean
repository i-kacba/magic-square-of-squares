import MagicSquareResearch.Edge01AbelFormTrace
import MagicSquareResearch.Edge01AbelGlobalLineSum
import MagicSquareResearch.Edge01AbelOppositeResidue

/-! Reciprocity for the actual principal relation at 43. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Cantor
open MagicSquareCenter.MixedAbelGlobalResidue (pRat)
open MagicSquareCenter.MixedAbelBoundary (logPartial)
open scoped PowerSeries Classical
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43
local notation "T" => (PowerSeries.X : O⟦X⟧)
local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra

/-- At every truncation, the two annular residues of this principal
logarithm are the finite global trace sum for the corresponding form. -/
theorem finite_residue_sum43 (A : ExactAnchor43) : FiniteResidueSum43 A := by
  intro x y h yn t s tx sy tr sr m k f rel c z den repr g₀ g₁ P Q j L₀ L₁ H₀ H₁
  let r₀ : Radius := ⟨P.annulus.radius,P.annulus.radius_pos⟩
  let r₁ : Radius := ⟨Q.annulus.radius,Q.annulus.radius_pos⟩
  let rs : r₀.val<1 := P.annulus.radius_lt_one
  let ss : r₁.val<1 := Q.annulus.radius_lt_one
  have sm₀ : ‖((A.x-1:O):K)‖<r₀.val :=
    (P.poles_inside (-k,A.x-1) (by simp [ordPoles])).trans_lt P.annulus.surrounds
  have sm₁ : ‖((t-1:O):K)‖<r₀.val :=
    (P.poles_inside (m,t-1) (by simp [ordPoles])).trans_lt P.annulus.surrounds
  have sm₂ : ‖(A.w:K)‖<r₁.val :=
    (Q.poles_inside (-k,A.w) (by simp [ramPoles])).trans_lt Q.annulus.surrounds
  obtain ⟨U,V,HC⟩ := supported_trace_annular A t tr (r₀:=r₀) (r₁:=r₁) rs ss sm₀ sm₁ sm₂
  let q := traceSupport A t
  let p := denominatorPolynomial A x m k
  let hd := scaled_denominator_unit A tx m k
  let W := localLog z p c j hd
  let X₀ := scaledAbscissa (r:=r₀) rs (1+T)
  let X₁ := scaledAbscissa (r:=r₁) ss A.branch.x
  let e₀ := traceAnnular X₀ U
  let e₁ := traceAnnular X₁ V
  have den_eq : den=Edge01Abel.base p := denominator_base A x m k
  have J₀ : L₀=annularLocalEvaluation A.ordinary.finiteDisk rs U W := by
    apply H₀.unique
    change Rep rs (aeval (normalizedDisk A.ordinary.finiteDisk z den c-1) (logPartial j)) _
    rw [den_eq]
    exact localLog_disk_rep A.ordinary.finiteDisk rs U z p c j hd
  have J₁ : L₁=annularLocalEvaluation A.branch.finiteDisk ss V W := by
    apply H₁.unique
    change Rep ss (aeval (normalizedDisk A.branch.finiteDisk z den c-1) (logPartial j)) _
    rw [den_eq]
    exact localLog_disk_rep A.branch.finiteDisk ss V z p c j hd
  have eval_forms (w₀ w₁ : O⟦X⟧) (wFix : flip (integral (r:=r₁) ss w₁)=integral (r:=r₁) ss w₁)
      (a b : K)
      (weights₀ : (C a+C b*X).eval₂ scalar X₀=scalar (4620:K)*integral (r:=r₀) rs w₀)
      (weights₁ : (C a+C b*X).eval₂ scalar X₁=scalar (4620:K)*integral (r:=r₁) ss w₁) :
      annularResidue rs (w₀*A.ordinary.A) L₀+annularResidue ss (w₁*A.branch.A) L₁=0 := by
    obtain ⟨other,Rother,other_zero⟩ := opposite_finite_residue_zero A h yn tx sy sr rel c repr
      (R:=r₀) rs (w₀*A.ordinary.A) j
    have JO : other=annularLocalEvaluation A.ordinary.oppositeDisk rs U W := by
      apply Rother.unique
      rw [denominator_base]
      exact localLog_disk_rep A.ordinary.oppositeDisk rs U z p c j hd
    have eOrd := ordinary_form_trace rs A.ordinary U W w₀
    rw [←JO,←J₀,←map_mul] at eOrd
    change annularResidue rs (w₀*A.ordinary.A) L₀-
      annularResidue rs (w₀*A.ordinary.A) other=
      annRes ((scalar (4620:K)*integral (r:=r₀) rs w₀*e₀ W.im)*D X₀) at eOrd
    rw [other_zero,sub_zero] at eOrd
    have eBranch := branch_form_trace ss A.branch V W w₁ wFix
    rw [←J₁,←map_mul] at eBranch
    change annularResidue ss (w₁*A.branch.A) L₁=
      annRes ((scalar (4620:K)*integral (r:=r₁) ss w₁*e₁ W.im)*D X₁)/2 at eBranch
    let B : K[X] := C a+C b*X
    let u : TraceAway q := tracePoly q B*W.im
    have H := HC u
    change annRes (e₀ u*D X₀)+annRes (e₁ u*D X₁)/2=_ at H
    have re : e₀ u=scalar (4620:K)*integral (r:=r₀) rs w₀*e₀ W.im := by
      change traceAnnular X₀ U (tracePoly q B*W.im)=_
      rw [map_mul,traceAnnular_poly,weights₀]
    have im : e₁ u=scalar (4620:K)*integral (r:=r₁) ss w₁*e₁ W.im := by
      change traceAnnular X₁ V (tracePoly q B*W.im)=_
      rw [map_mul,traceAnnular_poly,weights₁]
    rw [eOrd,eBranch,←re,←im,H]
    have M : q.Monic := supportProduct_monic _
    have S : q.Splits := supportProduct_splits _
    apply trace_global_sum M S u
    have same := congrArg QuadraticAlgebra.im (pairLocalLog_rational M.ne_zero z p c j hd)
    change traceRational M.ne_zero W.im=(scaledLog z p c j).im at same
    have J : traceRational M.ne_zero u=(scaledLog z p c j).im*pRat B := by
      change traceRational M.ne_zero (tracePoly q B*W.im)=_
      rw [map_mul,traceRational_poly,same,mul_comm]
    rw [J]
    exact scaledLog_trace_infinity A h yn rel repr c j a b
  constructor
  · have H := eval_forms 1 1 (by rw [map_one,map_one]) 4620 0
      (by simp [eval₂_C])
      (by simp [eval₂_C])
    simpa only [one_mul] using H
  · have H := eval_forms (1+T) A.branch.x (branch_x_fixed ss A.branch) 0 1
      (by simp [eval₂_X,X₀,scaledAbscissa])
      (by simp [eval₂_X,X₁,scaledAbscissa])
    simpa only [A.ordinary.second_form,A.branch.second_form] using H

theorem principal_abel_exact43 :
    PrincipalAbel43 exactAnchor43.ideal exactAnchor43.ordinary exactAnchor43.L₀ exactAnchor43.L₁ :=
  principal_abel_of_finite_residue_sum exactAnchor43 (finite_residue_sum43 exactAnchor43)

/-- The remaining arithmetic hypothesis compares the affine divisor-class
rank with the rank in the Selmer dimension identity. -/
theorem edge_collision_exact43 {r s : ℕ} (dim : r+2+s=5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s)
    (rank_identification : Module.rank ℤ DivisorClass ≤ (r : Cardinal))
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 :=
  edge_collision_of_exact_anchor_abel dim hRank hSha rank_identification principal_abel_exact43 hl hu hs

#print axioms finite_residue_sum43
#print axioms principal_abel_exact43
#print axioms edge_collision_exact43

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
