import MagicSquareResearch.EFERungeACComposite
import MagicSquareResearch.EFERungeBDComposite
import MagicSquareResearch.EFECompositeAggregation

/-! Runge exclusion for all four EFE matrices on coprime outer blocks. -/
namespace ThreePrimeResidual.EFEComposite

open EFEExceptional

theorem no_layout (m : Matrix) {a b c : G}
    (A : Primitive a) (C : Primitive c) (ao : Odd (normZ a)) (co : Odd (normZ c))
    (ag : 1 < normZ a) (cg : 1 < normZ c)
    (cop : (normZ a).natAbs.Coprime (normZ c).natAbs) (bn : b ≠ 0) :
    ¬ HasLayout m a b c := by
  intro L
  obtain ⟨o,ori⟩ := orientation_of_layout m L
  have det := signed_to_determinant m o ori (pow_ne_zero _ bn)
  cases m with
  | first => exact EFERungeACComposite.determinant_ne_zero false _ _ _ A C ao co ag cg cop det
  | second => exact EFERungeBDComposite.no_composite_determinant false _ _ _ A C ao co ag cg cop det
  | third => exact EFERungeACComposite.determinant_ne_zero true _ _ _ A C ao co ag cg cop det
  | fourth => exact EFERungeBDComposite.no_composite_determinant true _ _ _ A C ao co ag cg cop det

theorem no_realization (m : Matrix) {a b c : G} : ¬ Realization m a b c := by
  intro H
  exact no_layout m H.ap H.cp H.ao H.co H.ag H.cg H.ac (nonzero_of_norm_gt H.bg) H.layout

theorem rootSet_empty (m : Matrix) : rootSet m = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro e ⟨a,b,c,h,_⟩
  exact no_realization m h

/-- Only the outer groups need distinct and disjoint prime support. -/
theorem no_aggregate_layout (m : Matrix) (xs zs : List PrimeRow) {b : G}
    (xn : xs ≠ []) (zn : zs ≠ []) (xp : xs.Pairwise (fun a c => a.base ≠ c.base))
    (zp : zs.Pairwise (fun a c => a.base ≠ c.base))
    (xz : ∀ a ∈ xs, ∀ c ∈ zs, a.base ≠ c.base) (bn : b ≠ 0) :
    ¬ HasLayout m (aggregate xs) b (aggregate zs) :=
  no_layout m (aggregate_primitive xs xp) (aggregate_primitive zs zp)
    (aggregate_odd xs) (aggregate_odd zs) (aggregate_norm_gt_one xn) (aggregate_norm_gt_one zn)
    ((coprime_norm_aggregates_iff xs zs).mpr xz) bn

/-- Column contribution of a list of oriented prime rows, before aggregation. -/
def rowProduct (m : Matrix) (row : Fin 3) (col : Fin 4) (xs : List PrimeRow) : G :=
  (xs.map (fun x => factor x.generator ((x.depth:ℤ)*blockExponent row)
    ((x.depth:ℤ)*EFEExceptional.weights m row col))).prod

theorem no_row_product_layout (m : Matrix) (xs ys zs : List PrimeRow)
    (xn : xs ≠ []) (zn : zs ≠ []) (xp : xs.Pairwise (fun a c => a.base ≠ c.base))
    (zp : zs.Pairwise (fun a c => a.base ≠ c.base))
    (xz : ∀ a ∈ xs, ∀ c ∈ zs, a.base ≠ c.base) :
    let off := fun j => offset (rowProduct m 0 j xs * rowProduct m 1 j ys * rowProduct m 2 j zs)
    ¬ Layout (off 0) (off 1) (off 2) (off 3) := by
  have bn : aggregate ys ≠ 0 := by
    intro eq
    have H := aggregate_odd ys
    simp [eq,normZ] at H
  have h := no_aggregate_layout m xs zs xn zn xp zp xz bn
  unfold HasLayout at h
  rw [←full_columns_eq] at h
  have col (j : Fin 4) : EFEExceptional.column m (aggregate xs) (aggregate ys) (aggregate zs) j =
      rowProduct m 0 j xs * rowProduct m 1 j ys * rowProduct m 2 j zs := by
    change factor (aggregate xs) (blockExponent 0) _ *
      factor (aggregate ys) (blockExponent 1) _ * factor (aggregate zs) (blockExponent 2) _ = _
    rw [factor_efe_aggregate, factor_efe_aggregate, factor_efe_aggregate]
    rfl
  simpa only [col] using h

#print axioms no_layout
#print axioms rootSet_empty
#print axioms no_aggregate_layout
#print axioms no_row_product_layout
end ThreePrimeResidual.EFEComposite
