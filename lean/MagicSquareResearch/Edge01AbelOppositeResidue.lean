import MagicSquareResearch.Edge01AbelReciprocity

/-! Regularity of the finite logarithm on the inactive ordinary sheet. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Annular
open MagicSquareCenter.MixedAbelBoundary (logPartial)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43
local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra
local instance : Algebra ℚ BoundedDisk43 := rationalScalar43.toAlgebra

private theorem disk_residue_zero {r : Radius} (rs : r.val<1) (w : BoundedDisk43) :
    (disk rs w).coeff (-1)=0 := by
  obtain ⟨e,a,ha⟩ := IsLocalization.Away.surj uniformizer43 w
  change w*(includeSeries43 uniformizer43)^e=includeSeries43 a at ha
  have E := congrArg (fun x : BoundedDisk43 => (disk rs x).coeff (-1)) ha
  have hc : disk rs (includeSeries43 uniformizer43)=Annular.scalar (r:=r) ((43:O):K) := disk_C rs 43
  rw [map_mul,map_pow,hc,←map_pow,mul_comm,
    disk_integral,up_neg _ (by norm_num)] at E
  change (mono 0 (((43:O):K)^e)*disk rs w).coeff (-1)=0 at E
  rw [mono_mul,sub_zero] at E
  exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (by norm_num))

/-- The actual finite logarithm on the conjugate ordinary sheet contributes
zero against any integral differential coefficient on that sheet. -/
theorem opposite_finite_residue_zero (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) (rs : reduce43 s=3)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    (c : Kˣ) {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k))
    {R : Radius} (R₁ : R.val<1) (W : Edge01Abel.Series) (j : ℕ) :
    let g := normalizedDisk A.ordinary.oppositeDisk z (A.denominator x m k) c
    ∃ L : Annular.Series R, Rep R₁ (aeval (g-1) (logPartial j)) L ∧ annularResidue R₁ W L=0 := by
  intro g
  obtain ⟨u,hu⟩ := A.opposite_principal_unit h yn rx sy rs rel repr
  let b := (u:BoundedDisk43)*diskScalar43 ((c:K)⁻¹)
  have bg : g=diskFrac43 b := by
    change (diskFrac43 (A.ordinary.oppositeDisk.restrict z) /
      diskFrac43 (A.ordinary.oppositeDisk.restrict (A.denominator x m k))) /
      embedScalar (c:K)=diskFrac43 b
    rw [hu,div_eq_mul_inv,←map_inv₀ embedScalar]
    exact (map_mul diskFrac43 _ _).symm
  let ϕ : BoundedDisk43 →ₐ[ℚ] F :=
    { toRingHom := diskFrac43
      commutes' := fun _ => rfl }
  let v : BoundedDisk43 := aeval (b-1) (logPartial j)
  refine ⟨disk R₁ v,?_,?_⟩
  · have eq : diskFrac43 v=aeval (g-1) (logPartial j) := by
      change ϕ (aeval (b-1) (logPartial j))=_
      rw [←Polynomial.aeval_algHom_apply,map_sub,map_one,show ϕ b=g from bg.symm]
    rw [←eq]
    exact Rep.regular v
  · rw [annularResidue,←disk_series,←map_mul]
    exact disk_residue_zero R₁ _

#print axioms opposite_finite_residue_zero

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
