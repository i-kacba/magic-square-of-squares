import MagicSquareResearch.BinaryDepthPhaseRows
import MagicSquareResearch.SquarefreeDoublePairRows
import MagicSquareResearch.SquarefreeThreeRowProfiles

/-! Transport ternary kernel catalogues to the actual normalized matrices. -/
namespace MagicSquareCenter.BinaryDepthPhase

open ThreePrimeResidual GaussianWords PhaseRelations
open ThreePrimeResidual.Physical.Binary
open SquarefreeDenseBlocks (digitWeight digitWeight_complement polarity)
open SquarefreeProfileCertificate (Profile)
open SquarefreeResidualProfiles (entries)
open SquarefreeDoublePair (rowVector)

private def orient (s : Bool) (d : Digit) : Digit := if s then d else complement d

private theorem orient_twice (s : Bool) (d : Digit) : orient s (orient s d)=d := by
  cases s <;> fin_cases d <;> decide

private theorem orient_weight (s : Bool) (d : Digit) :
    digitWeight (orient s d)=polarity s*digitWeight d := by
  cases s <;> simp [orient,polarity,digitWeight_complement]

private def patternRow (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (v : Fin 4 → Digit) :
    Fin 4 → ℚ := fun j => digitWeight (orient (sg j) (v (σ j)))

private theorem rows_from_patterns {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx)
    {m : ℕ} (u : Fin 4 → ℚ) (patterns : Fin m → Fin 4 → Digit)
    (table : ∀ v : Fin 4 → Digit, (∃ o : Fin 4, ∀ j, j≠o → v j≠1) →
      (∑ j, u j * digitWeight (v j))=0 →
      ∃ t, v=patterns t ∨ v=(fun j => complement (patterns t j)))
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : (fun j => polarity (sg j)*u (σ j))∈LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∀ i, ∃ t, (valuationMatrix e idx).row i=patternRow σ sg (patterns t) ∨
      (valuationMatrix e idx).row i= -(patternRow σ sg (patterns t)) := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at K
  intro i
  let R := (valuationMatrix e idx).row i
  choose d dW using fun j => binary_weight (depth_pos he i) (binary i j)
  let v (l : Fin 4) := orient (sg (σ.symm l)) (d (σ.symm l))
  have O (l : Fin 4) : digitWeight (v l)=polarity (sg (σ.symm l))*R (σ.symm l) := by
    dsimp only [v]
    rw [orient_weight,←dW]
    rfl
  have zero : ∑ l, u l*digitWeight (v l)=0 := by
    rw [←Equiv.sum_comp σ (fun l => u l*digitWeight (v l))]
    have E := congrFun K i
    change (∑ j, R j*(polarity (sg j)*u (σ j)))=0 at E
    simpa only [O,Equiv.symm_apply_apply,mul_assoc,mul_left_comm,mul_comm] using E
  obtain ⟨o,extremal⟩ := (row_extremal he prim sq π idx norm bound fit i).2
  have shape : ∃ o : Fin 4, ∀ l, l≠o → v l≠1 := by
    refine ⟨σ o,?_⟩
    intro l ne bal
    have N : σ.symm l≠o := fun E => ne (by rw [←E,σ.apply_symm_apply])
    have E := O l
    rw [bal,show digitWeight 1=0 by norm_num [digitWeight]] at E
    have sg0 : polarity (sg (σ.symm l))≠0 := by cases sg (σ.symm l) <;> norm_num [polarity]
    have Z : R (σ.symm l)=0 := (mul_eq_zero.mp E.symm).resolve_left sg0
    have H : |R (σ.symm l)|=1 := extremal (σ.symm l) N
    rw [Z,abs_zero] at H
    norm_num at H
  obtain ⟨t,P⟩ := table v shape zero
  have I (j : Fin 4) : d j=orient (sg j) (v (σ j)) := by
    dsimp only [v]
    rw [σ.symm_apply_apply,orient_twice]
  refine ⟨t,?_⟩
  rcases P with pos|neg
  · left
    funext j
    change weight (e.factorization i) (idx i j)=digitWeight (orient (sg j) (patterns t (σ j)))
    rw [dW j,I j,pos]
  · right
    funext j
    change weight (e.factorization i) (idx i j)= -digitWeight (orient (sg j) (patterns t (σ j)))
    rw [dW j,I j,neg,orient_weight,orient_weight,digitWeight_complement,mul_neg]

private theorem card_types_le {ι κ : Type*} [Fintype ι]
    (R : ι → Fin 4 → ℚ) (S : κ → Fin 4 → ℚ) (J : Finset κ)
    (covers : ∀ i, ∃ t ∈ J, R i=S t ∨ R i= -S t) :
    (projectiveRowTypes R).card ≤ J.card := by
  classical
  let f (t : κ) := Quotient.mk rowSignSetoid (S t)
  have incl : projectiveRowTypes R ⊆ J.image f := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t,ht,eq⟩ := covers i
    exact Finset.mem_image.mpr ⟨t,ht,(Quotient.sound (s := rowSignSetoid) eq).symm⟩
  exact (Finset.card_le_card incl).trans Finset.card_image_le

private def smallProfile : Fin 5 → Profile :=
  ![(1,1,1,1),(1,1,1,2),(1,1,2,3),(1,2,2,3),(1,2,3,4)]

private def smallPatterns : Fin 5 → Fin 3 → Fin 4 → Digit :=
  ![![![2,2,0,0],![2,0,2,0],![2,0,0,2]],
    ![![1,2,2,0],![2,1,2,0],![2,2,1,0]],
    fun t j => SquarefreeThreeRowProfiles.columns .oneOneTwoThree j t,
    fun t j => SquarefreeThreeRowProfiles.columns .oneTwoTwoThree j t,
    ![![2,0,0,2],![2,1,2,0],![2,2,0,1]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_table (p : Fin 5) : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) →
    (∑ j, (entries (smallProfile p) j:ℚ)*digitWeight (v j))=0 →
    ∃ t : Fin 3, v=smallPatterns p t ∨ v=(fun j => complement (smallPatterns p t j)) := by
  fin_cases p <;> decide +kernel

/-- All full-support profiles other than 1122 from the height-four list
have at most three projective ternary types. -/
theorem exclude_small_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) (p : Profile)
    (hp : p=(1,1,1,1) ∨ p=(1,1,1,2) ∨ p=(1,1,2,3) ∨ p=(1,2,2,3) ∨ p=(1,2,3,4))
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : (fun j => polarity (sg j)*(entries p (σ j):ℚ))∈LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    False := by
  classical
  have ⟨t,h⟩ : ∃ t : Fin 5, smallProfile t=p := by
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  rw [←h] at K
  have rows := rows_from_patterns he prim sq π idx norm bound fit binary
    (fun j => (entries (smallProfile t) j:ℚ)) (smallPatterns t) (small_table t) σ sg K
  have low := card_types_le (valuationMatrix e idx).row
    (fun l => patternRow σ sg (smallPatterns t l)) Finset.univ
    (fun i => let ⟨l,L⟩ := rows i; ⟨l,Finset.mem_univ _,L⟩)
  have high := four_projective_row_types he prim distinct sq π idx norm bound fit binary
  simp only [Finset.card_univ,Fintype.card_fin] at low
  change 4≤(projectiveRowTypes (valuationMatrix e idx).row).card at high
  omega

/-- The existing four 1122 types must all occur at a binary primitive center. -/
theorem all_double_pair_rows {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : SquarefreeDoublePair.coefficient σ sg∈LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∀ t : Fin 4, ∃ i : e.primeFactors, (valuationMatrix e idx).row i=rowVector σ sg t ∨
      (valuationMatrix e idx).row i= -(rowVector σ sg t) := by
  classical
  have rows := rows_from_patterns he prim sq π idx norm bound fit binary
    SquarefreeDoublePair.profile (fun t j => SquarefreeDoublePair.pattern j t)
    SquarefreeDoublePair.profile_rows σ sg K
  intro t
  by_contra absent
  have low := card_types_le (valuationMatrix e idx).row (rowVector σ sg) (Finset.univ.erase t)
    (fun i => by
      obtain ⟨l,L⟩ := rows i
      have E : (valuationMatrix e idx).row i=rowVector σ sg l ∨
          (valuationMatrix e idx).row i= -(rowVector σ sg l) := L
      have ne : l≠t := fun h => absent ⟨i,h ▸ E⟩
      exact ⟨l,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,E⟩)
  have high := four_projective_row_types he prim distinct sq π idx norm bound fit binary
  rw [Finset.card_erase_of_mem (Finset.mem_univ t),Finset.card_univ,Fintype.card_fin] at low
  change 4≤(projectiveRowTypes (valuationMatrix e idx).row).card at high
  omega

#print axioms exclude_small_profiles
#print axioms all_double_pair_rows
end MagicSquareCenter.BinaryDepthPhase

