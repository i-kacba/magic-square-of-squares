import MagicSquareResearch.OneInteriorPhaseCore

/-! Full-rank binary submatrices have the height-four profile certificate. -/
namespace MagicSquareCenter.OneInteriorPhase
open ThreePrimeResidual GaussianWords PhaseRelations
open SquarefreeProfileCertificate

private theorem lift_binary_forms {e : ℕ} {idx : e.primeFactors → Fin 4 → ℕ}
    (p : e.primeFactors) (spans : (valuationMatrix e idx).row p ∈
      Submodule.span ℚ (Set.range (binaryMatrix idx p).row))
    (L : (Fin 4 → ℚ) →ₗ[ℚ] ℚ) (K : ∀ i, L ((binaryMatrix idx p).row i)=0) :
    ∀ i, L ((valuationMatrix e idx).row i)=0 := by
  intro i
  by_cases P : i=p
  · subst i
    apply LinearMap.mem_ker.mp
    have le : Submodule.span ℚ (Set.range (binaryMatrix idx p).row)≤LinearMap.ker L :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr (K i))
    exact le spans
  · exact K ⟨i,P⟩

/-- If the binary portion already has rank three, its ternary cofactor
normal remains a normal of the original four columns. -/
theorem binary_rank_three_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank=3)
    (binaryRank : (binaryMatrix idx p).rank=3) :
    ∃ c : Fin 4 → ℤ, c≠0 ∧
      (fun j => (c j:ℚ))∈LinearMap.ker (valuationMatrix e idx).mulVecLin ∧ profile c∈profiles := by
  have spans : (valuationMatrix e idx).row p ∈
      Submodule.span ℚ (Set.range (binaryMatrix idx p).row) := by
    rcases binary_rank_split p rank with ⟨r,_⟩|⟨_,r⟩
    · omega
    · exact r
  let M := valuationMatrix e idx
  let B := binaryMatrix idx p
  choose U Ubound Ueq using fun i j => binary_integer he H i j
  have sp (i : BinaryRows p) : Sparse (U i) := by
    obtain ⟨o,E⟩ := (row_extremal he prim sq π idx norm bound fit i.val).2
    refine ⟨o,fun j n z => ?_⟩
    have Q := E j n
    change |B.row i j|=1 at Q
    rw [←Ueq,z,Int.cast_zero,abs_zero] at Q
    norm_num at Q
  have active (j : Fin 4) : ∃ i, U i j≠0 := by
    by_contra! h
    let L : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j
    have bv (i : BinaryRows p) : L (B.row i)=0 := by
      change B.row i j=0
      rw [←Ueq,h,Int.cast_zero]
    have z := lift_binary_forms p spans L bv p
    change M.row p j=0 at z
    have Q := exceptional_shape he prim sq π idx norm bound fit H j
    have A : (if j=s then (1:ℚ)/2 else 1)≠0 := by split <;> norm_num
    have C : signRow (M.row p) j≠0 := by unfold signRow; split <;> norm_num
    exact (mul_ne_zero A C) (Q.symm.trans z)
  have apart (j l : Fin 4) (ne : j≠l) : ¬((∀ i, U i j=U i l) ∨ ∀ i, U i j= -U i l) := by
    intro bad
    apply columns_separated π (fun i => e.factorization i) (BinaryDepthPhase.depth_pos he)
      idx bound distinct fit ne
    let J : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j
    let T : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj l
    rcases bad with E|E
    · left
      let L : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := J - T
      have bv (i : BinaryRows p) : L (B.row i)=0 := by
        change B.row i j-B.row i l=0
        rw [←Ueq,←Ueq,E,sub_self]
      exact fun i => sub_eq_zero.mp (lift_binary_forms p spans L bv i)
    · right
      let L : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := J + T
      have bv (i : BinaryRows p) : L (B.row i)=0 := by
        change B.row i j+B.row i l=0
        rw [←Ueq,←Ueq,E,Int.cast_neg,neg_add_cancel]
      exact fun i => eq_neg_of_add_eq_zero_left (lift_binary_forms p spans L bv i)
  obtain ⟨_,c,_,_,cn,ker,rel,height⟩ := CenterBoundedDepthRelation.rank_three_integer_relation
    B.row U (fun _ => 1) binaryRank (fun _ => Nat.one_pos)
    (fun i => (row_extremal he prim sq π idx norm bound fit i.val).1)
    (fun i j => by simpa only [Nat.cast_one,one_mul] using Ueq i j)
  let v (j : Fin 4) := (c j:ℚ)
  let L : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := (dotProductBilin ℚ ℚ).flip v
  have dis (i : BinaryRows p) : L (B.row i)=0 := congrFun (LinearMap.mem_ker.mp ker) i
  have K : v∈LinearMap.ker M.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact lift_binary_forms p spans L dis i
  have ht : ∀ j, |c j|≤4 := by simpa using height
  exact ⟨c,cn,K,profile_of_normal U c Ubound sp active apart cn ht rel⟩

#print axioms binary_rank_three_profiles
end MagicSquareCenter.OneInteriorPhase

