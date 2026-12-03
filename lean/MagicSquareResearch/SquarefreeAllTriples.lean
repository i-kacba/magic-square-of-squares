import MagicSquareResearch.SquarefreeTripleRank
import MagicSquareResearch.EdgeEdgeProgressionPhysical
import MagicSquareResearch.SquareSignedSubsets

/-! At a squarefree center root any three of the four physical columns are independent. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual GlobalQuartet PhaseRelations

def edgeColumns (other : Bool) : Fin 3 → Fin 4 := ![2,3,if other then 1 else 0]

private def extendEdges (other : Bool) (c : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![if other then 0 else c 2, if other then c 2 else 0, c 0, c 1]

private theorem extended_edge_kernel {e : ℕ} (one : ∀ i : e.primeFactors, e.factorization i=1)
    (idx : e.primeFactors → Fin 4 → ℕ) (other : Bool) (c : Fin 3 → ℤ)
    (rel : ∀ i, ∑ j, c j*((idx i (edgeColumns other j):ℤ)-1)=0) :
    (fun j => (extendEdges other c j:ℚ)) ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  funext i
  change (∑ j, weight (e.factorization i) (idx i j)*(extendEdges other c j:ℚ))=0
  have E := rel i
  cases other <;> simp [Fin.sum_univ_three,edgeColumns] at E <;>
    simp [Fin.sum_univ_four,extendEdges,weight,one,mul_comm] <;>
    rw [add_comm (_ + _) _, ←add_assoc] at E <;> exact_mod_cast E

theorem squarefree_edge_triple_independent {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (other : Bool) :
    LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      weight (e.factorization i) (idx i (edgeColumns other j))) := by
  have one := squarefree_depth_one he sf
  apply squarefree_selected_triple he sf distinct π idx bound fit (edgeColumns other)
      (by cases other <;> decide)
  · intro s R
    let n := extendEdges other (fun j => signInt (s j))
    have small : ∀ j, |n j|≤1 := by
      intro j
      fin_cases j <;> cases other <;> simp [n,extendEdges,signInt] <;> split <;> decide
    have nonzero : n≠0 := by
      intro eq
      have := congrFun eq 2
      cases h : s 0 <;> simp [n,extendEdges,signInt,h] at this
    exact signed_exponents_not_in_kernel he distinct sq π idx N bound fit n small nonzero
      (extended_edge_kernel one idx other (fun j => signInt (s j)) R)
  · intro s d R
    have E := extended_edge_kernel one idx other (fun j => edgeEdgeProgressionCoeff d j (s j)) R
    exact edge_edge_progression_not_in_kernel he distinct π idx N bound fit other d (s 0) (s 1) (s 2) E

/-- Deleting any one column leaves a linearly independent triple in its natural order. -/
theorem squarefree_triple_independent {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (o : Fin 4) :
    LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      weight (e.factorization i) (idx i (o.succAbove j))) := by
  let p : Fin 3 → Fin 3 := ![2,0,1]
  have inj : Function.Injective p := by decide
  have edges (t : Bool) := (squarefree_edge_triple_independent he sf distinct sq π idx N bound fit t).comp p inj
  have corners := squarefree_corner_triple_independent he sf distinct π idx N bound fit
  fin_cases o
  · change LinearIndependent ℚ (fun j (i : e.primeFactors) => weight (e.factorization i) (idx i ((0:Fin 4).succAbove j)))
    rw [show (0:Fin 4).succAbove=edgeColumns true ∘ p from by decide]
    exact edges true
  · change LinearIndependent ℚ (fun j (i : e.primeFactors) => weight (e.factorization i) (idx i ((1:Fin 4).succAbove j)))
    rw [show (1:Fin 4).succAbove=edgeColumns false ∘ p from by decide]
    exact edges false
  · change LinearIndependent ℚ (fun j (i : e.primeFactors) => weight (e.factorization i) (idx i ((2:Fin 4).succAbove j)))
    rw [show (2:Fin 4).succAbove=cornerColumns true from by decide]
    exact corners true
  · change LinearIndependent ℚ (fun j (i : e.primeFactors) => weight (e.factorization i) (idx i ((3:Fin 4).succAbove j)))
    rw [show (3:Fin 4).succAbove=cornerColumns false from by decide]
    exact corners false

theorem squarefree_kernel_full_support {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {v : Fin 4 → ℚ} (K : v ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin)
    (nonzero : v≠0) (o : Fin 4) : v o≠0 := by
  intro zero
  let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
  change M.mulVecLin v=0 at K
  have independent := squarefree_triple_independent he sf distinct sq π idx N bound fit o
  have rel : (∑ j : Fin 3, v (o.succAbove j) • (fun i => M i (o.succAbove j)))=0 := by
    funext i
    have H := congrFun K i
    change (∑ j, M i j*v j)=0 at H
    rw [Fin.sum_univ_succAbove _ o,zero,mul_zero,zero_add] at H
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using H
  have all := Fintype.linearIndependent_iff.mp independent (fun j => v (o.succAbove j)) rel
  apply nonzero
  funext l
  obtain rfl|different := eq_or_ne l o
  · exact zero
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq different
    exact all j

#print axioms squarefree_triple_independent
#print axioms squarefree_kernel_full_support
end MagicSquareCenter.GaussianWords
