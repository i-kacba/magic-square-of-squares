import MagicSquareResearch.CenterBoundedDepthRelationDet

/-! Integer cofactors from actual rows of a rank-three matrix with four columns. -/
namespace CenterBoundedDepthRelation

open scoped BigOperators
open Matrix Module

/-- Laplace coefficients for the last row of a four-by-four matrix. -/
def cofactors {A : Type*} [CommRing A] (T : Matrix (Fin 3) (Fin 4) A) (j : Fin 4) : A :=
  (-1) ^ (3 + j.val) * (T.submatrix id j.succAbove).det

private theorem append_det {A : Type*} [CommRing A] (T : Matrix (Fin 3) (Fin 4) A)
    (v : Fin 4 → A) :
    (Matrix.of (Fin.snoc (α := fun _ => Fin 4 → A) T v)).det = ∑ j, v j * cofactors T j := by
  let M := Matrix.of (Fin.snoc (α := fun _ => Fin 4 → A) T v)
  change M.det = _
  rw [Matrix.det_succ_row M (Fin.last 3)]
  apply Finset.sum_congr rfl
  intro j _
  have B : M.submatrix (Fin.last 3).succAbove j.succAbove = T.submatrix id j.succAbove := by
    ext i l
    change (Fin.snoc (α := fun _ => Fin 4 → A) T v ((Fin.last 3).succAbove i)) (j.succAbove l) = T i (j.succAbove l)
    rw [Fin.succAbove_last_apply]
    exact congrFun (Fin.snoc_castSucc (α := fun _ => Fin 4 → A) v T i) _
  rw [B]
  change (-1 : A) ^ (3+j.val) * (Fin.snoc (α := fun _ => Fin 4 → A) T v (Fin.last 3)) j *
    (T.submatrix id j.succAbove).det = v j * cofactors T j
  rw [show Fin.snoc (α := fun _ => Fin 4 → A) T v (Fin.last 3) = v from Fin.snoc_last (α := fun _ => Fin 4 → A) v T]
  unfold cofactors
  ac_rfl

private theorem cofactor_nonzero (T : Matrix (Fin 3) (Fin 4) ℚ)
    (independent : LinearIndependent ℚ T.row) : cofactors T ≠ 0 := by
  classical
  have I : LinearIndependent ℚ (fun i => T i) := independent
  obtain ⟨v, iv⟩ := exists_linearIndependent_snoc_of_lt_finrank I
    (by simp)
  let B := basisOfLinearIndependentOfCardEqFinrank iv
    (by simp : Fintype.card (Fin 4) = Module.finrank ℚ (Fin 4 → ℚ))
  have N : (Matrix.of (Fin.snoc (α := fun _ => Fin 4 → ℚ) T v)).det ≠ 0 := by
    simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank, Pi.basisFun_det_apply] using
      ((Pi.basisFun ℚ (Fin 4)).isUnit_det B).ne_zero
  intro z
  apply N
  rw [append_det, z]
  simp

private theorem cofactor_annihilates_row (T : Matrix (Fin 3) (Fin 4) ℚ) (i : Fin 3) :
    (∑ j, T i j * cofactors T j) = 0 := by
  rw [← append_det]
  apply Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last 3) (Fin.castSucc_ne_last i)
  change Fin.snoc (α := fun _ => Fin 4 → ℚ) T (T i) i.castSucc = Fin.snoc (α := fun _ => Fin 4 → ℚ) T (T i) (Fin.last 3)
  exact (Fin.snoc_castSucc (α := fun _ => Fin 4 → ℚ) (T i) T i).trans (Fin.snoc_last (α := fun _ => Fin 4 → ℚ) (T i) T).symm

private theorem choose_rows {ι : Type*} [Fintype ι] (R : ι → Fin 4 → ℚ)
    (rank : (Matrix.of R).rank = 3) :
    ∃ pick : Fin 3 → ι,
      LinearIndependent ℚ (fun i => R (pick i)) ∧
      Submodule.span ℚ (Set.range (fun i => R (pick i))) = Submodule.span ℚ (Set.range R) := by
  classical
  have dim : Module.finrank ℚ (Submodule.span ℚ (Set.range R)) = 3 := by
    rw [Matrix.rank_eq_finrank_span_row] at rank
    exact rank
  have H : ∃ f : Fin 3 → (Fin 4 → ℚ), (∀ i, f i ∈ Set.range R) ∧
      Submodule.span ℚ (Set.range f) = Submodule.span ℚ (Set.range R) ∧
      LinearIndependent ℚ f := by
    obtain ⟨B, sub, card, span, independent⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range R)
    let e := (B.equivFinOfCardEq (card.trans dim)).symm
    exact ⟨(↑) ∘ e, fun i => sub (e i).2, by simpa using span, independent.comp _ e.injective⟩
  obtain ⟨f, member, span, independent⟩ := H
  have member' : ∀ i, ∃ t, R t = f i := member
  choose pick equal using member'
  have eq : (fun i => R (pick i)) = f := funext equal
  refine ⟨pick, ?_, ?_⟩
  · rw [eq]
    exact independent
  · rw [eq]
    exact span

private theorem cast_cofactor (T : Matrix (Fin 3) (Fin 4) ℤ)
    (R : Matrix (Fin 3) (Fin 4) ℚ) (k : Fin 3 → ℕ)
    (scale : ∀ i j, (T i j : ℚ) = (k i : ℚ) * R i j) (j : Fin 4) :
    ((cofactors T j : ℤ) : ℚ) = (∏ i, (k i : ℚ)) * cofactors R j := by
  have E : (T.submatrix id j.succAbove).map (fun n => (n : ℚ)) =
      Matrix.of (fun i l => (k i : ℚ) * R.submatrix id j.succAbove i l) := by
    ext i l
    exact scale i (j.succAbove l)
  simp only [cofactors, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_det,
    E, Matrix.det_mul_column]
  ring

private theorem cofactor_bound (T : Matrix (Fin 3) (Fin 4) ℚ)
    (bounded : ∀ i j, |T i j| ≤ 1) (j : Fin 4) : |cofactors T j| ≤ 4 := by
  simpa only [cofactors, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
    det_abs_le_four (T.submatrix id j.succAbove) (fun i l => bounded i (j.succAbove l))

/-- The selected row indices are actual indices of the full matrix.
The cofactor vector of their integer rows annihilates every rational row,
and also every denominator-cleared row. -/
theorem rank_three_integer_relation {ι : Type*} [Fintype ι]
    (R : ι → Fin 4 → ℚ) (U : ι → Fin 4 → ℤ) (k : ι → ℕ)
    (rank : (Matrix.of R).rank = 3) (positive : ∀ i, 0 < k i)
    (bounded : ∀ i j, |R i j| ≤ 1)
    (scale : ∀ i j, (U i j : ℚ) = (k i : ℚ) * R i j) :
    ∃ (pick : Fin 3 → ι) (c : Fin 4 → ℤ),
      LinearIndependent ℚ (fun i => R (pick i)) ∧
      c = cofactors (Matrix.of (fun i => U (pick i))) ∧ c ≠ 0 ∧
      (fun j => (c j : ℚ)) ∈ LinearMap.ker (Matrix.of R).mulVecLin ∧
      (∀ i, (∑ j, U i j * c j) = 0) ∧
      ∀ j, |c j| ≤ (4 * ∏ i : Fin 3, k (pick i) : ℕ) := by
  classical
  obtain ⟨pick, ind, span⟩ := choose_rows R rank
  let T := Matrix.of (fun i => R (pick i))
  let V := Matrix.of (fun i => U (pick i))
  let c := cofactors V
  let D : ℚ := ∏ i : Fin 3, (k (pick i) : ℚ)
  have Dpos : 0 < D := Finset.prod_pos (fun i _ => by exact_mod_cast positive (pick i))
  have H (j : Fin 4) : (c j : ℚ) = D * cofactors T j :=
    cast_cofactor V T (fun i => k (pick i)) (fun i j => scale (pick i) j) j
  have cne : c ≠ 0 := by
    intro z
    apply cofactor_nonzero T ind
    funext j
    have eq := H j
    rw [z, Pi.zero_apply, Int.cast_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left Dpos.ne'
  let dot : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := (dotProductBilin ℚ ℚ).flip (cofactors T)
  have ker : Submodule.span ℚ (Set.range R) ≤ LinearMap.ker dot := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (cofactor_annihilates_row T i)
  have vanish (i : ι) : (∑ j, R i j * cofactors T j) = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_range_self i)))
  have normalized (i : ι) : (∑ j, R i j * (c j : ℚ)) = 0 := by
    calc
      _ = D * (∑ j, R i j * cofactors T j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [H]
        ring
      _ = 0 := by rw [vanish, mul_zero]
  refine ⟨pick, c, ind, rfl, cne, ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    exact normalized i
  · intro i
    have C : (∑ j, (U i j : ℚ) * (c j : ℚ)) = 0 := by
      simp only [scale, mul_assoc, ← Finset.mul_sum, normalized, mul_zero]
    exact_mod_cast C
  · intro j
    have B : |(c j : ℚ)| ≤ 4 * D := by
      rw [H, abs_mul, abs_of_pos Dpos, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (cofactor_bound T (fun i l => bounded (pick i) l) j) Dpos.le
    dsimp [D] at B
    exact_mod_cast B

#print axioms rank_three_integer_relation

end CenterBoundedDepthRelation
