import MagicSquareResearch.BinaryDepthPhase
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A depth-two strict index, with all other prime rows binary. -/
namespace MagicSquareCenter.OneInteriorPhase
open ThreePrimeResidual GaussianWords PhaseRelations
open BinaryDepthPhase (depth_pos binary_weight)
open SquarefreeDenseBlocks (digitWeight)

structure OneInterior {e : ℕ} (idx : e.primeFactors → Fin 4 → ℕ)
    (p : e.primeFactors) (special : Fin 4) : Prop where
  depth : e.factorization p=2
  strict : idx p special=1 ∨ idx p special=3
  binary : ∀ i : e.primeFactors, i≠p → ∀ j, idx i j=0 ∨
    idx i j=e.factorization i ∨ idx i j=2*e.factorization i

abbrev BinaryRows {e : ℕ} (p : e.primeFactors) := {i : e.primeFactors // i≠p}

abbrev binaryMatrix {e : ℕ} (idx : e.primeFactors → Fin 4 → ℕ) (p : e.primeFactors) :
    Matrix (BinaryRows p) (Fin 4) ℚ :=
  (valuationMatrix e idx).submatrix Subtype.val id

abbrev signRow (R : Fin 4 → ℚ) (j : Fin 4) : ℚ := if 0≤R j then 1 else -1

/-- The strict column consumes the one possible nonextreme slot. -/
theorem exceptional_shape {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) :
    ∀ j, (valuationMatrix e idx).row p j =
      (if j=s then (1:ℚ)/2 else 1)*signRow ((valuationMatrix e idx).row p) j := by
  let R := (valuationMatrix e idx).row p
  have special : |R s|=(1:ℚ)/2 := by
    change |weight (e.factorization p) (idx p s)|=(1:ℚ)/2
    rw [H.depth]
    rcases H.strict with h|h <;> norm_num [weight,h]
  obtain ⟨o,other⟩ := (row_extremal he prim sq π idx norm bound fit p).2
  have eq : o=s := by
    by_contra ne
    have := other s (Ne.symm ne)
    change |R s|=1 at this
    rw [special] at this
    norm_num at this
  intro j
  have size : |R j|=(if j=s then (1:ℚ)/2 else 1) := by
    by_cases h : j=s
    · simpa [h] using special
    · rw [if_neg h]
      exact other j (by simpa [eq] using h)
  change R j = _ * signRow R j
  rw [←size]
  by_cases h : 0≤R j
  · simp [signRow,h,abs_of_nonneg h]
  · simp [signRow,h,abs_of_neg (lt_of_not_ge h)]

theorem binary_integer {e : ℕ} {idx : e.primeFactors → Fin 4 → ℕ} {p : e.primeFactors}
    {s : Fin 4} (he : 0<e) (H : OneInterior idx p s) (i : BinaryRows p) (j : Fin 4) :
    ∃ z : ℤ, |z|≤1 ∧ (z:ℚ)=(binaryMatrix idx p).row i j := by
  obtain ⟨t, ht⟩ := binary_weight (depth_pos he i.val) (H.binary i.val i.property j)
  refine ⟨(t.val:ℤ)-1,?_,?_⟩
  · have := t.isLt
    rw [abs_le]
    omega
  · rw [show (binaryMatrix idx p).row i j=weight (e.factorization i.val) (idx i.val j) from rfl,ht]
    simp [digitWeight]

/-- The binary row span and the exceptional row generate the whole row span. -/
theorem row_span_eq {e : ℕ} {idx : e.primeFactors → Fin 4 → ℕ} (p : e.primeFactors) :
    Submodule.span ℚ (Set.range (valuationMatrix e idx).row) =
      Submodule.span ℚ (Set.range (binaryMatrix idx p).row) ⊔
      Submodule.span ℚ { (valuationMatrix e idx).row p } := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases E : i=p
    · subst i
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i,E⟩,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.val,rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨p,rfl⟩

/-- At physical rank three, the binary part either has rank two and gains
one row, or already has rank three and spans the exceptional row. -/
theorem binary_rank_split {e : ℕ} {idx : e.primeFactors → Fin 4 → ℕ} (p : e.primeFactors)
    (rank : (valuationMatrix e idx).rank=3) :
    ((binaryMatrix idx p).rank=2 ∧ (valuationMatrix e idx).row p ∉
      Submodule.span ℚ (Set.range (binaryMatrix idx p).row)) ∨
    ((binaryMatrix idx p).rank=3 ∧ (valuationMatrix e idx).row p ∈
      Submodule.span ℚ (Set.range (binaryMatrix idx p).row)) := by
  let S := Submodule.span ℚ (Set.range (binaryMatrix idx p).row)
  let v := (valuationMatrix e idx).row p
  rw [Matrix.rank_eq_finrank_span_row,row_span_eq p] at rank
  change Module.finrank ℚ (↥(S ⊔ Submodule.span ℚ {v}))=3 at rank
  rw [Matrix.rank_eq_finrank_span_row]
  change (Module.finrank ℚ S=2 ∧ v∉S) ∨ (Module.finrank ℚ S=3 ∧ v∈S)
  by_cases h : v∈S
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v S).mpr h)] at rank
    exact Or.inr ⟨rank,h⟩
  · have dim := Submodule.finrank_sup_span_singleton h
    rw [rank] at dim
    exact Or.inl ⟨by omega,h⟩

/-- Integer kernel certificate with uniform height eight, including the
depth-two row at most once in the chosen three-row basis. -/
theorem bounded_normal {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧
    ∃ n : Fin 4 → ℤ, n≠0 ∧ (fun j => (n j:ℚ))∈LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ j, |n j|≤8) ∧ 2∣n s := by
  classical
  let M := valuationMatrix e idx
  let k (i : e.primeFactors) : ℕ := if i=p then 2 else 1
  have kp (i) : 0<k i := by dsimp [k]; split <;> decide
  have rk := le_antisymm rank (rank_of_physical_words he prim distinct sq π idx norm bound fit)
  have integral (i : e.primeFactors) (j : Fin 4) : ∃ z : ℤ, (z:ℚ)=(k i:ℚ)*M i j := by
    by_cases t : i=p
    · subst i
      refine ⟨(idx p j:ℤ)-2,?_⟩
      change (((idx p j:ℤ)-2:ℤ):ℚ)=(k p:ℚ)*weight (e.factorization p) (idx p j)
      simp [k,weight,H.depth]
      ring
    · obtain ⟨z,_,Z⟩ := binary_integer he H (⟨i,t⟩ : BinaryRows p) j
      refine ⟨z,?_⟩
      change (z:ℚ)=(k i:ℚ)*(binaryMatrix idx p).row (⟨i,t⟩ : BinaryRows p) j
      simpa [k,t] using Z
  choose U eq using integral
  obtain ⟨pick,n,I,_,nn,K,dot,ht⟩ := CenterBoundedDepthRelation.rank_three_integer_relation
    M.row U k rk kp (fun i => (row_extremal he prim sq π idx norm bound fit i).1) eq
  have inj : Function.Injective pick := fun x y h => I.injective (congrArg M.row h)
  have product : (∏ i : Fin 3, k (pick i))≤2 := by
    by_cases hit : ∃ i, pick i=p
    · obtain ⟨i,hi⟩ := hit
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [k,hi]
      · intro j _ N
        have E : pick j≠p := fun h => N (inj (h.trans hi.symm))
        simp [k,E]
    · have E (i : Fin 3) : pick i≠p := fun h => hit ⟨i,h⟩
      simp [k,E]
  have hs : ∀ j, |n j|≤8 := fun j => (ht j).trans (by exact_mod_cast Nat.mul_le_mul_left 4 product)
  have strictU : U p s = -1 ∨ U p s = 1 := by
    have E := eq p s
    change (U p s:ℚ)=(k p:ℚ)*weight (e.factorization p) (idx p s) at E
    rw [H.depth] at E
    rcases H.strict with h|h
    · rw [h] at E
      left
      have Q : (U p s:ℚ) = -1 := by norm_num [k,weight] at E ⊢; linarith
      exact_mod_cast Q
    · rw [h] at E
      right
      have Q : (U p s:ℚ) = 1 := by norm_num [k,weight] at E ⊢; linarith
      exact_mod_cast Q
  have evenU {j : Fin 4} (hj : j≠s) : 2∣U p j := by
    have E := eq p j
    have F := exceptional_shape he prim sq π idx norm bound fit H j
    rw [if_neg hj] at F
    change (U p j:ℚ)=(k p:ℚ)*M.row p j at E
    rw [F] at E
    change (U p j:ℚ)=(k p:ℚ)*(1 * signRow (M.row p) j) at E
    by_cases h : 0≤M p j
    · have Q : (U p j:ℚ)=2 := by simpa [k,signRow,h] using E
      exact ⟨1,by exact_mod_cast (show (U p j:ℚ)=2*1 by norm_num [Q])⟩
    · have Q : (U p j:ℚ)= -2 := by simpa [k,signRow,h] using E
      exact ⟨-1,by exact_mod_cast (show (U p j:ℚ)=2*(-1) by norm_num [Q])⟩
  have sumEven : 2 ∣ ∑ j : Fin 3, U p (s.succAbove j) * n (s.succAbove j) := by
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (evenU (Fin.succAbove_ne _ _)) _)
  have D := dot p
  rw [Fin.sum_univ_succAbove _ s] at D
  have leftEven : 2∣U p s*n s := by
    have E : U p s*n s= -(∑ j : Fin 3, U p (s.succAbove j)*n (s.succAbove j)) := by omega
    rw [E,dvd_neg]
    exact sumEven
  rcases strictU with E|E <;> rw [E] at leftEven <;> simp at leftEven
  all_goals exact ⟨rk,n,nn,K,hs,leftEven⟩

#print axioms exceptional_shape
#print axioms binary_rank_split
#print axioms bounded_normal
end MagicSquareCenter.OneInteriorPhase

