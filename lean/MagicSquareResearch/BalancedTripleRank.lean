import MagicSquareResearch.SquarefreeAllTriples

/-! A dependence among three physical columns forces an unbalanced interior
Gaussian index on one of those columns, at arbitrary prime depths. -/
namespace MagicSquareCenter.GaussianWords
open ThreePrimeResidual GlobalQuartet PhaseRelations

private def pad (o : Fin 4) (c : Fin 3 → ℤ) : Fin 4 → ℤ := o.insertNth 0 c

private theorem padded_kernel {ι : Type*} (M : Matrix ι (Fin 4) ℚ)
    (o : Fin 4) (c : Fin 3 → ℤ) (R : ι → Fin 3 → ℤ)
    (rep : ∀ i j, (R i j:ℚ)=M i (o.succAbove j))
    (rel : ∀ i, ∑ j, c j*R i j=0) :
    (fun j => (pad o c j:ℚ)) ∈ LinearMap.ker M.mulVecLin := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  funext i
  change (∑ j, M i j*(pad o c j:ℚ))=0
  rw [Fin.sum_univ_succAbove _ o]
  simp only [pad,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Int.cast_zero,mul_zero,
    zero_add,←rep,mul_comm (R _ _:ℚ)]
  exact_mod_cast rel i

private theorem padded_progressions : ∀ (o : Fin 4) (d : Fin 3) (s : Fin 3 → Bool),
    let n := pad o (fun j => signInt (s j)*(if d=j then 2 else 1))
    (∃ (t : Bool) (k : Fin 3) (a b c : Bool), n=cornerProgressionExponents t k a b c) ∨
    (∃ (t : Bool) (k : Fin 3) (a b c : Bool), n=edgeEdgeProgressionExponents t k a b c) := by
  decide +kernel

/-- Only the three retained columns need balanced or extreme indices. All
other indices can occur at arbitrary depth. -/
theorem balanced_triple_independent {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (o : Fin 4) (balanced : ∀ (i : e.primeFactors) (j : Fin 4), j≠o →
      idx i j=0 ∨ idx i j=e.factorization i ∨ idx i j=2*e.factorization i) :
    LinearIndependent ℚ (fun j (i : e.primeFactors) =>
      weight (e.factorization i) (idx i (o.succAbove j))) := by
  classical
  let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    let H := Nat.mem_primeFactors.mp i.property
    H.1.factorization_pos_of_dvd he.ne' H.2.1
  have trit (i : e.primeFactors) (j : Fin 3) : ∃ t : ℤ, |t|≤1 ∧ (t:ℚ)=M i (o.succAbove j) := by
    have kn : (e.factorization i:ℚ)≠0 := by exact_mod_cast (pos i).ne'
    rcases balanced i _ (Fin.succAbove_ne o j) with H|H|H
    · exact ⟨-1, by decide, by simp [M,weight,H,kn]⟩
    · exact ⟨0, by decide, by simp [M,weight,H]⟩
    · exact ⟨1, by decide, by simp [M,weight,H]; field_simp [kn]; ring⟩
  choose R size rep using trit
  change LinearIndependent ℚ (fun j i => M i (o.succAbove j))
  simp_rw [←rep]
  apply ternary_triple_independent R size
  · intro j
    by_contra! zero
    let c (l : Fin 3) : ℤ := if l=j then 1 else 0
    have K := padded_kernel M o c R rep (fun i => by simp [c,zero i])
    have small (l : Fin 4) : |pad o c l|≤1 := by
      obtain rfl|ne := eq_or_ne l o
      · simp [pad]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
        simp only [pad,Fin.insertNth_apply_succAbove,c]
        split <;> decide
    have nz : pad o c≠0 := by
      intro E
      have atj := congrFun E (o.succAbove j)
      simp [pad,c] at atj
    exact signed_exponents_not_in_kernel he distinct sq π idx N bound fit _ small nz K
  · intro j l ne bad
    apply columns_separated π (fun i => e.factorization i) pos idx bound distinct fit
      (show o.succAbove j≠o.succAbove l from fun h => ne (Fin.succAbove_right_injective h))
    rcases bad with E|E
    · left; intro i; change M i (o.succAbove j)=M i (o.succAbove l); rw [←rep i j,←rep i l,E i]
    · right; intro i; change M i (o.succAbove j)= -(M i (o.succAbove l)); rw [←rep i j,←rep i l,E i,Int.cast_neg]
  · intro s rel
    let c (j : Fin 3) := signInt (s j)
    have small (l : Fin 4) : |pad o c l|≤1 := by
      obtain rfl|ne := eq_or_ne l o
      · simp [pad]
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
        cases H : s j <;> simp [pad,c,signInt,H]
    have nz : pad o c≠0 := by
      intro E
      have atj := congrFun E (o.succAbove 0)
      cases H : s 0 <;> simp [pad,c,signInt,H] at atj
    exact signed_exponents_not_in_kernel he distinct sq π idx N bound fit _ small nz
      (padded_kernel M o c R rep rel)
  · intro s d rel
    have K := padded_kernel M o _ R rep rel
    rcases padded_progressions o d s with ⟨t,k,x,y,z,E⟩|⟨t,k,x,y,z,E⟩ <;> rw [E] at K
    · exact corner_progression_not_in_kernel he distinct π idx N bound fit t k x y z K
    · exact edge_edge_progression_not_in_kernel he distinct π idx N bound fit t k x y z K

#print axioms balanced_triple_independent
end MagicSquareCenter.GaussianWords
