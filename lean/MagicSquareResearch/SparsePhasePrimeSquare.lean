import MagicSquareResearch.BalancedTripleRank
import MagicSquareResearch.CenterPhaseRelationsPhysical

/-! Arithmetic content of a torsion relation that omits an opposite pair. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual GlobalQuartet PhaseRelations

theorem dependent_triple_common_square {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (o : Fin 4) (dep : ¬ LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      weight (e.factorization i) (idx i (o.succAbove j)))) :
    ∃ (i : e.primeFactors) (j : Fin 4), j≠o ∧ 0 < idx i j ∧ idx i j < 2*e.factorization i ∧
      idx i j≠e.factorization i ∧ (i:ℕ)^2 ∣ e ∧ ((i:ℕ):ℤ)^2 ∣ directions a b j := by
  classical
  by_contra! none
  apply dep (balanced_triple_independent he distinct sq π idx N bound fit o ?_)
  intro i j ne
  by_contra! bad
  have B := bound i j
  have lo : 0 < idx i j := by omega
  have hi : idx i j < 2*e.factorization i := by omega
  have deep : 2≤e.factorization i := by omega
  have hp := Nat.mem_primeFactors.mp i.property
  have center : (i:ℕ)^2 ∣ e := (hp.1.pow_dvd_iff_le_factorization he.ne').mpr deep
  have nr : ¬TwoPrimeCenter.Regular (e.factorization i) (idx i j) := by
    rintro (eq|eq) <;> omega
  have D := TwoPrimeCenter.block_exception (N i) (bound i j) nr
  have W := D.trans (Finset.dvd_prod_of_mem
    (fun l : e.primeFactors => TwoPrimeCenter.block (π l) (e.factorization l) (idx l j)) (Finset.mem_univ i))
  have O := FullPrime.rational_square_divides_offset W
  change ((i:ℕ):ℤ)^2 ∣ offset (columnWords π (fun i => e.factorization i) idx j) at O
  apply none i j ne lo hi bad.2.1 center
  rcases abs_eq_abs.mp (fit j) with H|H <;> rw [H] at O
  · exact O
  · exact dvd_neg.mp O

/-- On a primitive square, a torsion relation omitting a pair forces a
repeated prime of the center root whose square also divides a retained offset. -/
theorem sparse_phase_common_square {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (n : Fin 4 → ℤ) (nz : n≠0) (o : Fin 4) (zero : n o=0)
    (torsion : (∏ j, gaussPhase (w j)^n j)^4=1) :
    ∃ (p : ℕ) (j : Fin 4), j≠o ∧ p.Prime ∧ p%4=1 ∧ p^2 ∣ e ∧ (p:ℤ)^2 ∣ directions a b j ∧
      (2≤j → p%8=1) := by
  obtain ⟨π,idx,u,N,B,U,F,sub,_⟩ := physical_word_phase_relations he prim distinct sq w wn fit
  have cols (j) : |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fit]
  let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
  have K : (fun j => (n j:ℚ)) ∈ LinearMap.ker M.mulVecLin := sub (Submodule.subset_span ⟨n,rfl,torsion⟩)
  have dep : ¬LinearIndependent ℚ (fun j i => M i (o.succAbove j)) := by
    intro I
    have rel : (∑ j : Fin 3, (n (o.succAbove j):ℚ) • (fun i => M i (o.succAbove j)))=0 := by
      funext i
      have H := congrFun (LinearMap.mem_ker.mp K) i
      change ∑ j, M i j*(n j:ℚ)=0 at H
      rw [Fin.sum_univ_succAbove _ o,zero,Int.cast_zero,mul_zero,zero_add] at H
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using H
    have Z := Fintype.linearIndependent_iff.mp I (fun j => (n (o.succAbove j):ℚ)) rel
    apply nz
    funext l
    obtain rfl|different := eq_or_ne l o
    · exact zero
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq different
      exact_mod_cast Z j
  obtain ⟨i,j,ne,_,_,_,center,offsetSq⟩ :=
    dependent_triple_common_square he distinct sq π idx N B cols o dep
  have hp := Nat.mem_primeFactors.mp i.property
  refine ⟨i,j,ne,hp.1,primitive_center_prime_mod_four hp.1 hp.2.1 prim sq,center,offsetSq,?_⟩
  intro edge
  apply primitive_center_edge_prime_mod_eight hp.1 hp.2.1 prim sq
  have div := (dvd_pow_self ((i:ℕ):ℤ) (by decide : 2≠0)).trans offsetSq
  fin_cases j
  · exact False.elim ((by decide : ¬(2:Fin 4)≤0) edge)
  · exact False.elim ((by decide : ¬(2:Fin 4)≤1) edge)
  · exact Or.inl div
  · exact Or.inr div

#print axioms dependent_triple_common_square
#print axioms sparse_phase_common_square
end MagicSquareCenter.GaussianWords
