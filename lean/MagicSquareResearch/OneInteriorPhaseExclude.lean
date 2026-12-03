import MagicSquareResearch.OneInteriorPhaseOrthant

/-! Two exceptional-row oriented profiles force a physically impossible retained triple. -/
namespace MagicSquareCenter.OneInteriorPhase
open ThreePrimeResidual GaussianWords PhaseRelations GlobalQuartet
open ThreePrimeResidual.Physical.Binary
open SquarefreeDenseBlocks (digitWeight digitWeight_complement)
open BinaryDepthPhase (depth_pos binary_weight)

def model : Bool → Fin 4 → ℚ
  | false => ![2,-1,-1,1]
  | true => ![2,-3,1,1]

private def omitted (is1123 : Bool) : Fin 4 := if is1123 then 0 else 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem oriented_table (is1123 : Bool) : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, digitWeight (v j)*model is1123 j)=0 →
    ∃ r : Bool, ∀ j, j≠omitted is1123 → 0≤(signInt r:ℚ)*digitWeight (v j) := by
  cases is1123 <;> decide +kernel

private theorem exclude_by_table {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s)
    (m : Fin 4 → ℚ) (skipped : Fin 4)
    (table : ∀ v : Fin 4 → Digit, (∃ o : Fin 4, ∀ j, j≠o → v j≠1) →
      (∑ j, digitWeight (v j)*m j)=0 →
      ∃ r : Bool, ∀ j, j≠skipped → 0≤(signInt r:ℚ)*digitWeight (v j))
    (σ : Equiv.Perm (Fin 4))
    (K : (fun j => signRow ((valuationMatrix e idx).row p) j * m (σ j)) ∈
      LinearMap.ker (valuationMatrix e idx).mulVecLin) : False := by
  classical
  let M := valuationMatrix e idx
  let o := σ.symm (skipped)
  let c (j : Fin 4) : Bool := decide (0≤M p j)
  have cEq (j : Fin 4) : (signInt (c j):ℚ)=signRow (M.row p) j := by
    by_cases h : 0≤M p j <;> simp [c,h,signInt,signRow]
  have exceptional_pos (j : Fin 4) : 0<(signInt (c j):ℚ)*M.row p j := by
    have H' := exceptional_shape he prim sq π idx norm bound fit H j
    have A : (if j=s then (1:ℚ)/2 else 1)≠0 := by split <;> norm_num
    have C : signRow (M.row p) j≠0 := by unfold signRow; split <;> norm_num
    have rn : M.row p j≠0 := fun h => (mul_ne_zero A C) (H'.symm.trans h)
    rw [cEq]
    change 0<(if 0≤M.row p j then 1 else -1)*M.row p j
    split
    · rw [one_mul]
      exact lt_of_le_of_ne ‹0≤M.row p j› (Ne.symm rn)
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_not_ge ‹¬0≤M.row p j›)
  have rowSigns (i : e.primeFactors) : ∃ t : Bool, ∀ j, j≠o →
      0≤(signInt t:ℚ)*(signInt (c j):ℚ)*M.row i j := by
    by_cases h : i=p
    · subst i
      exact ⟨true,fun j _ => by simpa [signInt] using (exceptional_pos j).le⟩
    choose d dW using fun j => binary_weight (depth_pos he i) (H.binary i h j)
    let v (l : Fin 4) : Digit := if c (σ.symm l) then d (σ.symm l) else complement (d (σ.symm l))
    have O (l : Fin 4) : digitWeight (v l)=(signInt (c (σ.symm l)):ℚ)*M.row i (σ.symm l) := by
      change digitWeight (v l)=(signInt (c (σ.symm l)):ℚ)*
        weight (e.factorization i) (idx i (σ.symm l))
      rw [dW]
      cases S : c (σ.symm l) <;> simp [v,S,signInt,digitWeight_complement]
    obtain ⟨k,extreme⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    have shape : ∃ k : Fin 4, ∀ l, l≠k → v l≠1 := by
      refine ⟨σ k,fun l ne vl => ?_⟩
      have neq : σ.symm l≠k := fun eq => ne (by rw [←eq,σ.apply_symm_apply])
      have P : |M.row i (σ.symm l)|=1 := extreme (σ.symm l) neq
      have E := O l
      rw [vl,show digitWeight 1=0 by norm_num [digitWeight]] at E
      have C : (signInt (c (σ.symm l)):ℚ)≠0 := by
        cases c (σ.symm l) <;> norm_num [signInt]
      have Z := (mul_eq_zero.mp E.symm).resolve_left C
      rw [Z,abs_zero] at P
      norm_num at P
    have dot : ∑ l, digitWeight (v l)*m l=0 := by
      rw [←Equiv.sum_comp σ (fun l => digitWeight (v l)*m l)]
      have E := congrFun (LinearMap.mem_ker.mp K) i
      change (∑ j, M.row i j * (signRow (M.row p) j * m (σ j)))=0 at E
      simpa only [O,Equiv.symm_apply_apply,cEq,mul_assoc,mul_left_comm,mul_comm] using E
    obtain ⟨t,P⟩ := table v shape dot
    refine ⟨t,fun j jn => ?_⟩
    have J : σ j≠skipped := fun e => jn (by dsimp [o]; rw [←e,σ.symm_apply_apply])
    have Z := P (σ j) J
    simpa only [O,Equiv.symm_apply_apply,←mul_assoc] using Z
  choose r R using rowSigns
  have strict (j : Fin 4) (hj : j≠o) :
      0<(signInt (r p):ℚ)*(signInt (c j):ℚ)*M.row p j := by
    have N := R p j hj
    have P := exceptional_pos j
    cases t : r p
    · have E : (signInt (r p):ℚ)= -1 := by simp [t,signInt]
      rw [E,neg_one_mul,neg_mul] at N
      exact False.elim ((not_le_of_gt P) (neg_nonneg.mp N))
    · change 0<(1:ℚ)*(signInt (c j):ℚ)*M.row p j
      rwa [one_mul]
  exact strict_orthant_triple_excluded he prim distinct sq π idx norm bound fit p o r c R strict

/-- Neither the exceptional-column 1112 configuration nor the
exceptional-column 1123 configuration can be realized by the physical
words. The permutation labels coefficient positions in the given
board, and the argument works for each actual omitted direction. -/
theorem oriented_profile_excluded {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (is1123 : Bool)
    (σ : Equiv.Perm (Fin 4))
    (K : (fun j => signRow ((valuationMatrix e idx).row p) j * model is1123 (σ j)) ∈
      LinearMap.ker (valuationMatrix e idx).mulVecLin) : False :=
  exclude_by_table he prim distinct sq π idx norm bound fit H (model is1123) (omitted is1123)
    (oriented_table is1123) σ K

/-- The other oriented profiles excluded by the retained-triple bound. -/
def extraModel : Fin 5 → Fin 4 → ℚ :=
  ![![2,-2,0,1],![2,-5,1,3],![4,-5,1,2],![4,-5,-1,4],![2,-3,-3,5]]

private def extraOmit : Fin 5 → Fin 4 := ![2,3,2,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem extra_table (i : Fin 5) : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, digitWeight (v j)*extraModel i j)=0 →
    ∃ r : Bool, ∀ j, j≠extraOmit i → 0≤(signInt r:ℚ)*digitWeight (v j) := by
  fin_cases i <;> decide +kernel

theorem extra_oriented_profile_excluded {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (i : Fin 5)
    (σ : Equiv.Perm (Fin 4))
    (K : (fun j => signRow ((valuationMatrix e idx).row p) j * extraModel i (σ j)) ∈
      LinearMap.ker (valuationMatrix e idx).mulVecLin) : False :=
  exclude_by_table he prim distinct sq π idx norm bound fit H (extraModel i) (extraOmit i)
    (extra_table i) σ K

#print axioms oriented_profile_excluded
#print axioms extra_oriented_profile_excluded
end MagicSquareCenter.OneInteriorPhase

