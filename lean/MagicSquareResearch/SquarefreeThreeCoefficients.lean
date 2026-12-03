import MagicSquareResearch.CornerEdgeMatrix

/-! Possible magnitudes in a three-column relation for a squarefree center root. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual MagicSquares.Witness

/-- After sorting positive coefficient magnitudes and absorbing their signs into columns,
only 1:1:1 and 1:1:2 can occur for separated nonzero ternary columns. -/
theorem three_ternary_coefficients {ι : Type*} (A B C : ι → ℤ)
    (bounds : ∀ i, |A i|≤1 ∧ |B i|≤1 ∧ |C i|≤1)
    (nonA : ∃ i, A i≠0) (nonC : ∃ i, C i≠0) (apart : ¬∀ i, A i=B i)
    {x y z : ℤ} (pos : 0<x) (xy : x≤y) (yz : y≤z)
    (rel : ∀ i, x*A i+y*B i+z*C i=0) :
    x=y ∧ (z=x ∨ z=2*x) := by
  have classify (a b c : ℤ) (A : |a|≤1) (B : |b|≤1) (C : |c|≤1)
      (E : x*a+y*b+z*c=0) :
      (x<y → z=x+y → a=b) ∧ (x<y → z≠x+y → a=0) ∧
      (x=y → z≠x → z≠2*x → c=0) := by
    rw [abs_le] at A B C
    obtain ⟨_,_⟩ := A
    obtain ⟨_,_⟩ := B
    obtain ⟨_,_⟩ := C
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all <;> omega
  have D (i) := classify (A i) (B i) (C i) (bounds i).1 (bounds i).2.1 (bounds i).2.2 (rel i)
  have F : x=y := by
    by_contra ne
    have lt := lt_of_le_of_ne xy ne
    by_cases E : z=x+y
    · exact apart (fun i => (D i).1 lt E)
    · obtain ⟨i,H⟩ := nonA
      exact H ((D i).2.1 lt E)
  refine ⟨F,?_⟩
  by_contra! h
  obtain ⟨i,H⟩ := nonC
  exact H ((D i).2.2 F h.1 h.2)

theorem squarefree_active_column {e : ℕ} {a b : ℤ} (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (one : ∀ i : e.primeFactors, e.factorization i=1)
    (fit : ∀ j, |offset (PhaseRelations.columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (j : Fin 4) : ∃ i, (idx i j:ℤ)-1≠0 := by
  classical
  by_contra! H
  let w := PhaseRelations.columnWords π (fun i => e.factorization i) idx
  have F : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have nz := (MagicNumbers.magnitudes_of_fits distinct F).1 j
  have fixed : star (w j)=w j := by
    dsimp only [w,PhaseRelations.columnWords]
    rw [star_prod]
    apply Finset.prod_congr rfl
    intro i _
    have E : idx i j=1 := by have := H i; omega
    simp [TwoPrimeCenter.block,one,E,mul_comm]
  have E := congrArg (fun z : G => z.im) (show star ((w j)^2)=(w j)^2 by rw [star_pow,fixed])
  change offset (w j)≠0 at nz
  simp only [Zsqrtd.im_star] at E
  exact nz (by unfold offset; omega)

/-- Three distinct physical columns with coefficients sorted by magnitude.
The parameters s,t,u are the independent signs absorbed into the columns. -/
theorem squarefree_three_coefficients {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (one : ∀ i : e.primeFactors, e.factorization i=1)
    (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (PhaseRelations.columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {l m n : Fin 4} (lm : l≠m) (s t u : Bool)
    {x y z : ℤ} (pos : 0<x) (xy : x≤y) (yz : y≤z)
    (rel : ∀ i, x*(GlobalQuartet.signInt s*((idx i l:ℤ)-1))+
      y*(GlobalQuartet.signInt t*((idx i m:ℤ)-1))+z*(GlobalQuartet.signInt u*((idx i n:ℤ)-1))=0) :
    x=y ∧ (z=x ∨ z=2*x) := by
  let v (s : Bool) (j : Fin 4) (i : e.primeFactors) := GlobalQuartet.signInt s*((idx i j:ℤ)-1)
  have I (s : Bool) (j i) : |v s j i|≤1 := by
    have B := bound i j
    rw [one i] at B
    cases s <;> simp [v,GlobalQuartet.signInt,abs_le] <;> omega
  have active (s : Bool) (j) : ∃ i, v s j i≠0 := by
    obtain ⟨i,H⟩ := squarefree_active_column distinct π idx one fit j
    exact ⟨i,by cases s <;> simp [v,GlobalQuartet.signInt] <;> omega⟩
  have S := columns_separated π (fun i => e.factorization i) (fun i => by rw [one]; decide)
    idx bound distinct fit lm
  have apart : ¬∀ i, v s l i=v t m i := by
    intro H
    apply S
    cases s <;> cases t
    all_goals first
      | left; intro i; have P := H i; simp [v,GlobalQuartet.signInt] at P; simp [weight,one]; exact_mod_cast P
      | right; intro i; have P := H i; simp [v,GlobalQuartet.signInt] at P; simp [weight,one]; exact_mod_cast (show (idx i l:ℤ)-1=1-(idx i m:ℤ) by omega)
  exact three_ternary_coefficients (v s l) (v t m) (v u n) (fun i => ⟨I s l i,I t m i,I u n i⟩)
    (active s l) (active u n) apart pos xy yz rel

#print axioms three_ternary_coefficients
#print axioms squarefree_three_coefficients
end MagicSquareCenter.GaussianWords
