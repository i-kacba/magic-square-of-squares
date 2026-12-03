import MagicSquareResearch.TernaryTripleRank
import MagicSquareResearch.CornerProgressionPhysical

/-! Any two corners and one edge give three independent columns at a squarefree center root. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual GlobalQuartet PhaseRelations

def cornerColumns (minus : Bool) : Fin 3 → Fin 4 := ![0,1,if minus then 3 else 2]

def extendCorners (minus : Bool) (c : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![c 0,c 1,if minus then 0 else c 2,if minus then c 2 else 0]

theorem squarefree_depth_one {e : ℕ} (he : 0<e) (sf : Squarefree e) (i : e.primeFactors) :
    e.factorization i=1 := by
  obtain ⟨hp,dvd,_⟩ := Nat.mem_primeFactors.mp i.property
  have P := hp.factorization_pos_of_dvd he.ne' dvd
  have L := sf.natFactorization_le_one i
  omega

/-- Apply the ternary criterion to any three actual columns. The only required arithmetic
inputs exclude the signed triples with coefficient magnitudes (1,1,1) and (1,1,2). -/
theorem squarefree_selected_triple {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (col : Fin 3 → Fin 4) (inj : Function.Injective col)
    (units : ∀ s : Fin 3 → Bool, ¬∀ i, (∑ j, signInt (s j)*((idx i (col j):ℤ)-1))=0)
    (twice : ∀ (s : Fin 3 → Bool) (d : Fin 3), ¬∀ i,
      (∑ j, (signInt (s j)*(if d=j then 2 else 1))*((idx i (col j):ℤ)-1))=0) :
    LinearIndependent ℚ (fun j (i : e.primeFactors) => weight (e.factorization i) (idx i (col j))) := by
  let R (i : e.primeFactors) (j : Fin 3) : ℤ := (idx i (col j):ℤ)-1
  have one := squarefree_depth_one he sf
  have real (i : e.primeFactors) (j : Fin 3) : weight (e.factorization i) (idx i (col j))=(R i j:ℚ) := by
    simp [weight,one,R]
  have size (i j) : |R i j|≤1 := by
    have H := bound i (col j)
    rw [one i] at H
    dsimp [R]; rw [abs_le]; omega
  have active (j) := squarefree_active_column distinct π idx one fit (col j)
  have different (j l : Fin 3) (jl : j≠l) :
      ¬((∀ i, R i j=R i l) ∨ ∀ i, R i j= -R i l) := by
    have S := columns_separated π (fun i => e.factorization i) (fun i => by rw [one]; decide)
      idx bound distinct fit (inj.ne jl)
    intro bad
    apply S
    rcases bad with E|E
    · exact Or.inl (fun i => by rw [real,real]; exact_mod_cast E i)
    · exact Or.inr (fun i => by rw [real,real]; exact_mod_cast E i)
  simpa only [real] using ternary_triple_independent R size active different units twice

private theorem extended_kernel {e : ℕ} (one : ∀ i : e.primeFactors, e.factorization i=1)
    (idx : e.primeFactors → Fin 4 → ℕ) (minus : Bool) (c : Fin 3 → ℤ)
    (rel : ∀ i, ∑ j, c j*((idx i (cornerColumns minus j):ℤ)-1)=0) :
    (fun j => (extendCorners minus c j:ℚ)) ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  funext i
  change (∑ j, weight (e.factorization i) (idx i j)*(extendCorners minus c j:ℚ))=0
  have E := rel i
  cases minus <;> simp [Fin.sum_univ_three,cornerColumns] at E <;>
    simp [Fin.sum_univ_four,extendCorners,weight,one,mul_comm] <;> exact_mod_cast E

theorem squarefree_corner_triple_independent {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (minus : Bool) :
    LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      weight (e.factorization i) (idx i (cornerColumns minus j))) := by
  have one := squarefree_depth_one he sf
  apply squarefree_selected_triple he sf distinct π idx bound fit (cornerColumns minus)
      (by cases minus <;> decide)
  · intro s R
    exact corner_edge_not_in_kernel he distinct π idx N bound fit minus (s 0) (s 1) (s 2)
      (extended_kernel one idx minus (fun j => signInt (s j)) R)
  · intro s d R
    have E := extended_kernel one idx minus (fun j => cornerProgressionCoeff d j (s j)) R
    exact corner_progression_not_in_kernel he distinct π idx N bound fit minus d (s 0) (s 1) (s 2) E

#print axioms squarefree_selected_triple
#print axioms squarefree_corner_triple_independent
end MagicSquareCenter.GaussianWords
