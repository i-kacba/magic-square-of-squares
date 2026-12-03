import MagicSquareResearch.ThreeCompositeRowTypes
import MagicSquareResearch.SquarefreeResidualProfilesNormalization
import MagicSquareResearch.CenterBoundedDepthRelationCofactor

/-! Integral normalized rows for endpoint-or-midpoint indices at arbitrary depth. -/
namespace MagicSquareCenter.BinaryDepthPhase

open ThreePrimeResidual GaussianWords PhaseRelations
open ThreePrimeResidual.Physical.Binary
open SquarefreeDenseBlocks (digitWeight)
open SquarefreeProfileCertificate (profile profiles)

abbrev BinaryIndices (e : ℕ) (idx : e.primeFactors → Fin 4 → ℕ) : Prop :=
  ∀ i j, idx i j=0 ∨ idx i j=e.factorization i ∨ idx i j=2*e.factorization i

theorem depth_pos {e : ℕ} (he : 0<e) (i : e.primeFactors) : 0<e.factorization i := by
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp i.property
  exact prime.factorization_pos_of_dvd he.ne' dvd

theorem binary_weight {k a : ℕ} (pos : 0<k) (H : a=0 ∨ a=k ∨ a=2*k) :
    ∃ t : Digit, weight k a = digitWeight t := by
  have K : (k:ℚ)≠0 := by exact_mod_cast pos.ne'
  rcases H with h|h|h
  · exact ⟨0,by simp [h,weight,digitWeight,K]⟩
  · exact ⟨1,by simp [h,weight,digitWeight]⟩
  · refine ⟨2,?_⟩
    rw [h,weight,show digitWeight 2=1 by norm_num [digitWeight]]
    push_cast
    exact (div_eq_iff K).mpr (by ring)

/-- A column vanishing at every prime would be fixed by conjugation and have zero offset. -/
private theorem active_column {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (j : Fin 4) : ∃ i : e.primeFactors, weight (e.factorization i) (idx i j)≠0 := by
  classical
  by_contra! H
  let w := columnWords π (fun i => e.factorization i) idx
  have F : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have nz := (MagicNumbers.magnitudes_of_fits distinct F).1 j
  have fixed : star (w j)=w j := by
    dsimp only [w,columnWords]
    rw [star_prod]
    apply Finset.prod_congr rfl
    intro i _
    have K : (e.factorization i:ℚ)≠0 := by exact_mod_cast (depth_pos he i).ne'
    have h := H i
    unfold weight at h
    have bal : idx i j=e.factorization i := by
      exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right K)
    have E : 2*e.factorization i-e.factorization i=e.factorization i := by omega
    rw [bal]
    simp [TwoPrimeCenter.block,E,mul_comm]
  have E := congrArg (fun z : G => z.im) (show star ((w j)^2)=(w j)^2 by rw [star_pow,fixed])
  change offset (w j)≠0 at nz
  simp only [Zsqrtd.im_star] at E
  exact nz (by unfold offset; omega)

/-- The height-four cofactor certificate applies to the integral normalized rows.
The words and all fitting conditions remain those of the given center. -/
theorem physical_binary_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ ∃ c : Fin 4 → ℤ, c≠0 ∧
      (fun j => (c j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧ profile c∈profiles := by
  have rk := le_antisymm rank (rank_of_physical_words he prim distinct sq π idx norm bound fit)
  choose digits dig using fun i j => binary_weight (depth_pos he i) (binary i j)
  let R (i : e.primeFactors) (j : Fin 4) : ℤ := ((digits i j).val:ℤ)-1
  have cast (i j) : (R i j:ℚ)=weight (e.factorization i) (idx i j) := by
    rw [dig i j]
    simp [R,digitWeight]
  have size (i j) : |R i j|≤1 := by
    have h := (digits i j).isLt
    change (digits i j).val < 3 at h
    dsimp [R]
    rw [abs_le]
    omega
  have sparse' (i) : SquarefreeProfileCertificate.Sparse (R i) := by
    obtain ⟨k,K⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    refine ⟨k,fun j ne h => ?_⟩
    have N := K j ne
    change |weight (e.factorization i) (idx i j)|=1 at N
    rw [←cast i j,h,Int.cast_zero,abs_zero] at N
    norm_num at N
  have active (j) : ∃ i, R i j≠0 := by
    obtain ⟨i,H⟩ := active_column he distinct π idx fit j
    exact ⟨i,fun E => H (by rw [←cast,E,Int.cast_zero])⟩
  have apart (j l : Fin 4) (ne : j≠l) :
      ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l) := by
    intro bad
    apply columns_separated π (fun i => e.factorization i) (depth_pos he) idx bound distinct fit ne
    rcases bad with H|H
    · exact Or.inl (fun i => by rw [←cast i j,←cast i l,H i])
    · exact Or.inr (fun i => by rw [←cast i j,←cast i l,H i,Int.cast_neg])
  obtain ⟨p,c,_,_,cn,ker,rel,height⟩ := CenterBoundedDepthRelation.rank_three_integer_relation
    (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j)) R (fun _ => 1) rk (fun _ => Nat.one_pos)
    (fun i => (row_extremal he prim sq π idx norm bound fit i).1)
    (fun i j => by simpa only [Nat.cast_one,one_mul] using cast i j)
  have hc : ∀ j, |c j|≤4 := by simpa using height
  exact ⟨rk,c,cn,ker,SquarefreeProfileCertificate.profile_of_normal R c size sparse' active apart cn hc rel⟩

#print axioms physical_binary_profiles
end MagicSquareCenter.BinaryDepthPhase

