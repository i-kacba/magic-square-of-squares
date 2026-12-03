import MagicSquareResearch.CenterOffsetDenominator
import MagicSquareResearch.SquarefreeDoublePairRows
import MagicSquareResearch.SquarefreeResidualProfiles

/-! The signed 1122 normal assigns a unique, surjective type to the prime rows. -/
namespace MagicSquareCenter.OffsetDenominator.Profile

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open GaussianWords PhaseRelations SquarefreeDoublePair
open SquarefreeDenseBlocks (digitWeight digitWeight_complement polarity)

/-- Rows are compared up to one sign shared by all their columns. -/
def HasType (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (v : Fin 4 → ℚ) (t : Fin 4) :=
  v=rowVector σ sg t ∨ v= -(rowVector σ sg t)

theorem row_entry (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j t : Fin 4) :
    rowVector σ sg t j=polarity (sg j)*digitWeight (pattern (σ j) t) := by
  change digitWeight (if sg j then _ else _) = _
  cases sg j <;> simp [polarity,digitWeight_complement]

private theorem table_separates : ∀ t u : Fin 4,
    ((∀ l, digitWeight (pattern l t)=digitWeight (pattern l u)) ∨
     (∀ l, digitWeight (pattern l t)= -digitWeight (pattern l u))) → t=u := by decide +kernel

theorem HasType.unique {σ sg v t u} (A : HasType σ sg v t) (B : HasType σ sg v u) : t=u := by
  have C : rowVector σ sg t=rowVector σ sg u ∨ rowVector σ sg t= -rowVector σ sg u := by
    rcases A with A|A <;> rcases B with B|B <;> rw [A] at B
    · exact Or.inl B
    · exact Or.inr B
    · exact Or.inr (by simpa using congrArg Neg.neg B)
    · exact Or.inl (neg_inj.mp B)
  apply table_separates
  rcases C with E|E
  · left
    intro l
    have H := congrFun E (σ.symm l)
    rw [row_entry,row_entry,σ.apply_symm_apply] at H
    exact mul_left_cancel₀ (by cases sg (σ.symm l) <;> decide : polarity (sg (σ.symm l))≠0) H
  · right
    intro l
    have H := congrFun E (σ.symm l)
    rw [Pi.neg_apply,row_entry,row_entry,σ.apply_symm_apply,←mul_neg] at H
    exact mul_left_cancel₀ (by cases sg (σ.symm l) <;> decide : polarity (sg (σ.symm l))≠0) H

/-- Sorted columns 2 and 3 have a zero only at types 1 and 0, respectively. -/
theorem zero_iff {σ sg v t} (T : HasType σ sg v t) (j : Fin 4) :
    v j=0 ↔ (σ j=2 ∧ t=1) ∨ (σ j=3 ∧ t=0) := by
  have test : ∀ l t : Fin 4, digitWeight (pattern l t)=0 ↔ (l=2 ∧ t=1) ∨ (l=3 ∧ t=0) := by
    decide +kernel
  have sign : polarity (sg j)≠0 := by cases sg j <;> decide
  rcases T with rfl|rfl <;> simp [row_entry,sign,test]

private def switchDigit (s : Bool) (d : Digit) : Digit := if s then d else complement d

private theorem switched (s : Bool) (d : Digit) :
    digitWeight (switchDigit s d)=polarity s*digitWeight d := by
  cases s <;> simp [switchDigit,polarity,digitWeight_complement]

/-- Classify an arbitrary prime row, including additional primes of a repeated type. -/
private theorem classify {σ : Equiv.Perm (Fin 4)} {sg : Fin 4 → Bool} (d : Fin 4 → Digit)
    (extreme : ∃ o : Fin 4, ∀ j, j≠o → |digitWeight (d j)|=1)
    (ker : (∑ j, digitWeight (d j)*coefficient σ sg j)=0) :
    ∃ t, HasType σ sg (fun j => digitWeight (d j)) t := by
  let v (l : Fin 4) := switchDigit (sg (σ.symm l)) (d (σ.symm l))
  have V (j : Fin 4) : digitWeight (v (σ j))=polarity (sg j)*digitWeight (d j) := by
    simp [v,switched]
  have dot : ∑ l, SquarefreeDoublePair.profile l*digitWeight (v l)=0 := by
    rw [←Equiv.sum_comp σ (fun l => SquarefreeDoublePair.profile l*digitWeight (v l))]
    simpa only [V,coefficient,mul_assoc,mul_left_comm,mul_comm] using ker
  obtain ⟨o,O⟩ := extreme
  have shape : ∃ o : Fin 4, ∀ l, l≠o → v l≠1 := by
    refine ⟨σ o,?_⟩
    intro l ne bal
    have N : σ.symm l≠o := fun E => ne (by rw [←E,σ.apply_symm_apply])
    have Z := O _ N
    have H := V (σ.symm l)
    rw [σ.apply_symm_apply,bal,show digitWeight 1=0 by norm_num [digitWeight]] at H
    rcases mul_eq_zero.mp H.symm with bad|bad
    · cases h : sg (σ.symm l) <;> simp [h,polarity] at bad
    · rw [bad,abs_zero] at Z
      norm_num at Z
  obtain ⟨t,P⟩ := profile_rows v shape dot
  refine ⟨t,?_⟩
  rcases P with pos|neg
  · left
    funext j
    have H := V j
    rw [pos] at H
    rw [row_entry]
    cases S : sg j <;> simp_all [polarity]
  · right
    funext j
    have H := V j
    rw [neg] at H
    simp only [Pi.neg_apply,row_entry]
    cases S : sg j <;> simp_all [polarity,digitWeight_complement]

variable {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
  (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
  (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
  (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
  (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
  (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)

include he sf prim distinct sq norm bound fit

theorem type_assignment (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ F : e.primeFactors → Fin 4, Function.Surjective F ∧
      ∀ i : e.primeFactors, HasType σ sg (fun j => weight (e.factorization i) (idx i j)) (F i) := by
  classical
  have all := four_rows_required he sf prim distinct sq π idx norm bound fit σ sg
    (rank_of_physical_words he prim distinct sq π idx norm bound fit) K
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at K
  have C (i : e.primeFactors) : ∃ t, HasType σ sg (fun j => weight (e.factorization i) (idx i j)) t := by
    obtain ⟨hp,pe,_⟩ := Nat.mem_primeFactors.mp i.property
    have one := Nat.factorization_eq_one_of_squarefree sf hp pe
    let d (j : Fin 4) : Digit := ⟨idx i j,by have B := bound i j; omega⟩
    have W (j) : digitWeight (d j)=weight (e.factorization i) (idx i j) := by
      simp [d,digitWeight,weight,one]
    have X := (row_extremal he prim sq π idx norm bound fit i).2
    have E := congrFun K i
    change (∑ j, weight (e.factorization i) (idx i j)*coefficient σ sg j)=0 at E
    simpa only [W] using classify d (by simpa only [W] using X) (by simpa only [W] using E)
  choose F T using C
  exact ⟨F,fun t => by obtain ⟨i,H⟩ := all t; exact ⟨i,(T i).unique H⟩,T⟩

theorem normal_exists (rank : (valuationMatrix e idx).rank≤3) :
    ∃ σ sg, coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  obtain ⟨_,c,ne,K,_,P,_⟩ :=
    physical_squarefree_residual_profiles he sf prim distinct sq π idx norm bound fit rank
  obtain ⟨g,σ,sg,gp,E⟩ := (SquarefreeResidualProfiles.profile_1122_iff ne).mp P
  have cast (j : Fin 4) : (SquarefreeResidualProfiles.signed (1,1,2,2) σ sg j:ℚ)=coefficient σ sg j := by
    have coeff (k : Fin 4) : (SquarefreeResidualProfiles.entries (1,1,2,2) k:ℚ)=SquarefreeDoublePair.profile k := by
      fin_cases k <;> decide
    unfold SquarefreeResidualProfiles.signed coefficient
    push_cast
    rw [coeff]
    cases sg j <;> simp [GlobalQuartet.signInt,polarity]
  have scale : (fun j => (c j:ℚ))=(g:ℚ) • coefficient σ sg := by
    funext j
    simpa [cast,Pi.smul_apply,smul_eq_mul] using congrArg (fun t : ℤ => (t:ℚ)) (E j)
  rw [scale] at K
  exact ⟨σ,sg,((LinearMap.ker (valuationMatrix e idx).mulVecLin).smul_mem_iff
    (by exact_mod_cast gp.ne' : (g:ℚ)≠0)).mp K⟩

#print axioms type_assignment
#print axioms normal_exists
end MagicSquareCenter.OffsetDenominator.Profile
