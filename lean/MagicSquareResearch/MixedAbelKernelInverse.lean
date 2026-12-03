import MagicSquareResearch.MixedAbelKernelSeries
import MagicSquareResearch.MixedAbelKernelPrimitive

/-! Local inversion of the pair of primitives at the seed class. -/
namespace MagicSquareCenter.MixedAbelKernel

open MixedCantorLog MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance primeSevenAtAbelInverse : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "V₇" => Z₇×Z₇

private def ordInv (P : DiskPair) : Z₇ := ↑(ordUnit P).unit⁻¹
private def branchInv (P : DiskPair) : Z₇ := ↑(branchUnit P).unit⁻¹
private def gapInv (P : DiskPair) : Z₇ := ↑P.gap_unit.unit⁻¹

def linearPart (P : DiskPair) (r : V₇) : V₇ :=
  (ordInv P*r.1+branchInv P*r.2,
    P.xOrd*ordInv P*r.1+P.xBranch*branchInv P*r.2)

private def inversePart (P : DiskPair) : V₇ →+ V₇ where
  toFun r :=
    ((2*P.yOrd)*gapInv P*(r.2-P.xBranch*r.1),
      modelDerivative P.xBranch*gapInv P*(P.xOrd*r.1-r.2))
  map_zero' := by simp
  map_add' r s := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

private theorem ord_inv_mul (P : DiskPair) : (2*P.yOrd)*ordInv P=1 := by
  rw [←(ordUnit P).unit_spec]
  simp [ordInv]

private theorem branch_inv_mul (P : DiskPair) : modelDerivative P.xBranch*branchInv P=1 := by
  rw [←(branchUnit P).unit_spec]
  simp [branchInv]

private theorem gap_inv_mul (P : DiskPair) : (P.xOrd-P.xBranch)*gapInv P=1 := by
  rw [←P.gap_unit.unit_spec]
  simp [gapInv]

private theorem inverse_linear (P : DiskPair) (r : V₇) :
    inversePart P (linearPart P r)=r := by
  apply Prod.ext
  · change (2*P.yOrd)*gapInv P*
      (P.xOrd*ordInv P*r.1+P.xBranch*branchInv P*r.2-
        P.xBranch*(ordInv P*r.1+branchInv P*r.2))=r.1
    calc
      _ = ((2*P.yOrd)*ordInv P)*((P.xOrd-P.xBranch)*gapInv P)*r.1 := by ring
      _ = _ := by rw [ord_inv_mul,gap_inv_mul,one_mul,one_mul]
  · change modelDerivative P.xBranch*gapInv P*
      (P.xOrd*(ordInv P*r.1+branchInv P*r.2)-
        (P.xOrd*ordInv P*r.1+P.xBranch*branchInv P*r.2))=r.2
    calc
      _ = (modelDerivative P.xBranch*branchInv P)*((P.xOrd-P.xBranch)*gapInv P)*r.2 := by ring
      _ = _ := by rw [branch_inv_mul,gap_inv_mul,one_mul,one_mul]

private theorem linear_inverse (P : DiskPair) (r : V₇) :
    linearPart P (inversePart P r)=r := by
  have E : ordInv P*(inversePart P r).1=gapInv P*(r.2-P.xBranch*r.1) := by
    change ordInv P*((2*P.yOrd)*gapInv P*(r.2-P.xBranch*r.1))=_
    rw [show ordInv P*((2*P.yOrd)*gapInv P*(r.2-P.xBranch*r.1))=
      ((2*P.yOrd)*ordInv P)*(gapInv P*(r.2-P.xBranch*r.1)) by ring,ord_inv_mul,one_mul]
  have F : branchInv P*(inversePart P r).2=gapInv P*(P.xOrd*r.1-r.2) := by
    change branchInv P*(modelDerivative P.xBranch*gapInv P*(P.xOrd*r.1-r.2))=_
    rw [show branchInv P*(modelDerivative P.xBranch*gapInv P*(P.xOrd*r.1-r.2))=
      (modelDerivative P.xBranch*branchInv P)*(gapInv P*(P.xOrd*r.1-r.2)) by ring,
      branch_inv_mul,one_mul]
  apply Prod.ext
  · simp only [linearPart,E,F]
    calc
      _ = ((P.xOrd-P.xBranch)*gapInv P)*r.1 := by ring
      _ = _ := by rw [gap_inv_mul,one_mul]
  · simp only [linearPart,mul_assoc,E,F]
    calc
      _ = ((P.xOrd-P.xBranch)*gapInv P)*r.2 := by ring
      _ = _ := by rw [gap_inv_mul,one_mul]

def linearEquiv (P : DiskPair) : V₇ ≃ V₇ where
  toFun := linearPart P
  invFun := inversePart P
  left_inv := inverse_linear P
  right_inv := linear_inverse P

def abelCoordinates {P : DiskPair} (S : SeriesAt P) (r : V₇) : V₇ :=
  (primitiveDivSeven (ordForm S 0) r.1+primitiveDivSeven (branchForm S 0) r.2,
    primitiveDivSeven (ordForm S 1) r.1+primitiveDivSeven (branchForm S 1) r.2)

private def errorPair {P : DiskPair} (S : SeriesAt P) (r : V₇) : V₇ :=
  (remainder (ordForm S 0) r.1+remainder (branchForm S 0) r.2,
    remainder (ordForm S 1) r.1+remainder (branchForm S 1) r.2)

private theorem abel_decompose {P : DiskPair} (S : SeriesAt P) (r : V₇) :
    abelCoordinates S r=linearPart P r+errorPair S r := by
  apply Prod.ext <;> simp only [abelCoordinates,linearPart,errorPair,primitiveDivSeven,
    ordForm_const,branchForm_const,ordInv,branchInv,pow_zero,pow_one,one_mul,Prod.fst_add,Prod.snd_add] <;> abel

private theorem scaled_sub_bound (a b x y : Z₇) :
    ‖a*(x-b*y)‖ ≤ max ‖x‖ ‖y‖ := by
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans
  have h : ‖b*y‖≤‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one b)
  refine (le_trans ?_ (max_le_max_left _ h))
  simpa only [sub_eq_add_neg,norm_neg] using PadicInt.nonarchimedean x (-(b*y))

private theorem inverse_norm (P : DiskPair) (r : V₇) : ‖inversePart P r‖≤‖r‖ := by
  change max ‖(2*P.yOrd)*gapInv P*(r.2-P.xBranch*r.1)‖
    ‖modelDerivative P.xBranch*gapInv P*(P.xOrd*r.1-r.2)‖ ≤ max ‖r.1‖ ‖r.2‖
  apply max_le
  · simpa only [max_comm] using scaled_sub_bound ((2*P.yOrd)*gapInv P) P.xBranch r.2 r.1
  · rw [show P.xOrd*r.1-r.2= -(r.2-P.xOrd*r.1) by ring,mul_neg,norm_neg]
    simpa only [max_comm] using scaled_sub_bound (modelDerivative P.xBranch*gapInv P) P.xOrd r.2 r.1

private theorem error_difference {P : DiskPair} (S : SeriesAt P) (r t : V₇) :
    ‖errorPair S r-errorPair S t‖≤(1:ℝ)/7*‖r-t‖ := by
  have H (j : ℕ) :
      ‖(remainder (ordForm S j) r.1+remainder (branchForm S j) r.2)-
        (remainder (ordForm S j) t.1+remainder (branchForm S j) t.2)‖≤
        (1:ℝ)/7*max ‖r.1-t.1‖ ‖r.2-t.2‖ := by
    rw [show
      (remainder (ordForm S j) r.1+remainder (branchForm S j) r.2)-
        (remainder (ordForm S j) t.1+remainder (branchForm S j) t.2)=
      (remainder (ordForm S j) r.1-remainder (ordForm S j) t.1)+
        (remainder (branchForm S j) r.2-remainder (branchForm S j) t.2) by abel]
    apply (PadicInt.nonarchimedean _ _).trans
    apply max_le
    · exact (remainder_lipschitz _ _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact (remainder_lipschitz _ _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  exact max_le (H 0) (H 1)

/-- The normalized pair of primitives is invertible on the entire residue
disk by contraction after applying the inverse of its linear part. -/
theorem abel_coordinates_bijective {P : DiskPair} (S : SeriesAt P) :
    Function.Bijective (abelCoordinates S) := by
  have solve (target : V₇) : ∃! r : V₇, abelCoordinates S r=target := by
    let f (r : V₇) := inversePart P (target-errorPair S r)
    have contract : ContractingWith (1/7:NNReal) f := by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun r t => ?_⟩
      rw [dist_eq_norm,dist_eq_norm]
      change ‖inversePart P (target-errorPair S r)-inversePart P (target-errorPair S t)‖≤_
      rw [←map_sub]
      refine (inverse_norm P _).trans ?_
      rw [show target-errorPair S r-(target-errorPair S t)=
        -(errorPair S r-errorPair S t) by abel,norm_neg]
      simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using error_difference S r t
    let r := ContractingWith.fixedPoint f contract
    have rfixed : f r=r := contract.fixedPoint_isFixedPt
    have E : target-errorPair S r=linearPart P r := by
      have A := congrArg (linearPart P) rfixed
      change linearPart P (inversePart P (target-errorPair S r))=linearPart P r at A
      rwa [linear_inverse] at A
    refine ⟨r,?_,?_⟩
    · change abelCoordinates S r=target
      rw [abel_decompose,←E]
      abel
    · intro t h
      apply contract.fixedPoint_unique
      change abelCoordinates S t=target at h
      rw [abel_decompose] at h
      change inversePart P (target-errorPair S t)=t
      rw [←h,add_sub_cancel_right,inverse_linear]
  constructor
  · intro r t e
    obtain ⟨q,_,U⟩ := solve (abelCoordinates S t)
    exact (U r e).trans (U t rfl).symm
  · intro target
    obtain ⟨r,hr,_⟩ := solve target
    exact ⟨r,hr⟩

/-- Abel coordinates on the concrete integral Mumford chart. -/
def mumfordAbelEquiv (P : DiskPair) : IntegralChart ≃ V₇ :=
  diskMumfordEquiv.symm.trans ((Equiv.ofBijective _ (pointAt_bijective (seriesAt P))).symm.trans
    (Equiv.ofBijective _ (abel_coordinates_bijective (seriesAt P))))

theorem mumford_abel_at_parameters (P : DiskPair) (r : V₇) :
    mumfordAbelEquiv P ((pointAt (seriesAt P) r).toChart)=abelCoordinates (seriesAt P) r := by
  change (Equiv.ofBijective _ (abel_coordinates_bijective (seriesAt P)))
      ((Equiv.ofBijective _ (pointAt_bijective (seriesAt P))).symm
        (diskMumfordEquiv.symm (diskMumfordEquiv ((pointAt (seriesAt P)) r))))=_
  rw [Equiv.symm_apply_apply]
  change (Equiv.ofBijective _ (abel_coordinates_bijective (seriesAt P)))
    ((Equiv.ofBijective _ (pointAt_bijective (seriesAt P))).symm
      ((Equiv.ofBijective _ (pointAt_bijective (seriesAt P))) r))=_
  rw [Equiv.symm_apply_apply]
  rfl

#print axioms linearEquiv
#print axioms abel_coordinates_bijective
#print axioms mumfordAbelEquiv
#print axioms mumford_abel_at_parameters
end
end MagicSquareCenter.MixedAbelKernel
