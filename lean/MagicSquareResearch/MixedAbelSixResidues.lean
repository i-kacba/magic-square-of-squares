import MagicSquareResearch.MixedAbelFibreSum
import MagicSquareResearch.MixedAbelOrigin
import MagicSquareResearch.MixedAbelActualExpansionsRelation

/-! The global trace on the line and the three actual disk expansions for one function. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open MixedAbelRelation MixedCantorGeometry MixedCantorLog MixedAbelTraceSupport MixedAbelGlobalResidue
open MixedAbelDiskDivisor (Series)
open Polynomial
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

/-- It suffices to identify the three computed disk residues with the indicated
trace residues. The moving disk includes the two curve centers in this
identity; the inactive center contributes zero. -/
theorem disk_uniqueness_of_fibre_residues
    (identify : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (z : Bool) (a b : O) (t W : Series) (form : differential z a b t W)
      (x y : ℚ) (h : y^2=x*MixedPairHalf.D x) (hx : inDisk z x), x≠0 →
      ∀ (m n : ℤ) (f : (FractionRing Affine)ˣ),
      anchor^n*toPrincipalIdeal _ _ f=(diskDivisor h z)^m →
      ∀ (c : Kˣ)
        (M : ActualExpansion (normalize c (targetFunction z form f)) W m (parameter z x y))
        (U : ActualExpansion (normalize c (anchorFunction P true f)) (OrdinaryForm P a b) (-n) (ordParameter P Q))
        (V : ActualExpansion (normalize c (anchorFunction P false f)) (RamifiedForm P a b) (-n) (ramParameter P Q))
        (j : ℕ),
      let tr := (logApprox (f:FractionRing Affine) c j).im * pRat (C (a:K)+C (b:K)*X)
      M.expansion.residue j = resFinite (x:K) tr + resFinite 0 tr + resInfinity tr ∧
      U.expansion.residue j = resFinite (Q.xOrd:K) tr + resFinite (P.xOrd:K) tr ∧
      V.expansion.residue j = resFinite (Q.xBranch:K) tr + resFinite (P.xBranch:K) tr) :
    MixedGenusTwo.DiskUniqueness := by
  apply disk_uniqueness_of_nonzero_reciprocity
  intro P Q z a b t W form x y h hx xn m n f rel
  obtain ⟨c,⟨M⟩,⟨U⟩,⟨V⟩⟩ := actual_expansions P Q z a b t W form x y h hx m n f rel
  have sm : ‖parameter z x y‖≤(1:ℝ)/7 := by
    cases z with
    | true => exact (MixedChabautyDisk.affine_parameter h hx).1
    | false => exact (MixedChabautyDisk.infinity_parameter h hx).1
  apply period_of_three_disks P Q a b W m n _ sm M.expansion U.expansion V.expansion
  intro j
  obtain ⟨hm,hu,hv⟩ := identify P Q z a b t W form x y h hx xn m n f rel c M U V j
  rw [hm,hu,hv]
  have zero := MixedAbelFibreSum.six_trace_sum P Q h z hx xn m n f rel c j (C (a:K)+C (b:K)*X)
  dsimp only at zero
  linear_combination zero

#print axioms disk_uniqueness_of_fibre_residues
end
end MagicSquareCenter.MixedAbelActualExpansions
