import MagicSquareResearch.OneInteriorPhaseBinaryRank
import MagicSquareResearch.OneInteriorPhaseExclude
import Mathlib.Data.Fintype.Perm

/-! Exceptional-row orientation of the height-four profile catalogue. -/
namespace MagicSquareCenter.OneInteriorPhase
open ThreePrimeResidual GaussianWords PhaseRelations GlobalQuartet
open SquarefreeProfileCertificate
open SquarefreeResidualProfiles (entries signed decompose)

def remainingModel : Fin 4 → ℚ := ![4,-3,-1,2]

private def catalogue : Fin 8 → Profile :=
  ![(0,1,1,1),(0,1,1,2),(1,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,2,3),(1,2,2,3),(1,2,3,4)]

private def oriented (p : Fin 8) (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) : ℚ :=
  (signInt (sg j):ℚ)*(entries (catalogue p) (σ j):ℚ)

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem oriented_catalogue (p : Fin 8) :
    ∀ (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool),
      let v := oriented p σ sg
      v 0+2*(v 1+v 2+v 3)=0 →
      p=1 ∨ (∃ (m g : Bool) (τ : Equiv.Perm (Fin 4)), τ 0=0 ∧
        ∀ j, v j=(signInt g:ℚ)*model m (τ j)) ∨
      (∃ (g : Bool) (τ : Equiv.Perm (Fin 4)), τ 0=0 ∧
        ∀ j, v j=(signInt g:ℚ)*remainingModel (τ j)) := by
  fin_cases p
  · decide +kernel
  · exact fun _ _ _ => Or.inl rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem index_of_profile {p : Profile} (hp : p∈profiles) : ∃ t, catalogue t=p := by
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩

private def progressionMask (o h j : Fin 4) : ℤ := if j=o then 0 else if j=h then 2 else 1

set_option maxRecDepth 8192 in
private theorem progression_forms (o h : Fin 4) : o≠h → ∀ sg : Fin 4 → Bool,
    (∃ (minus : Bool) (d : Fin 3),
      (fun j => signInt (sg j)*progressionMask o h j) =
        cornerProgressionExponents minus d (sg 0) (sg 1) (sg (if minus then 3 else 2))) ∨
    (∃ (other : Bool) (d : Fin 3),
      (fun j => signInt (sg j)*progressionMask o h j) =
        edgeEdgeProgressionExponents other d (sg 2) (sg 3) (sg (if other then 1 else 0))) := by
  fin_cases o <;> fin_cases h <;> decide +kernel

private theorem progression_eq (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    signed (0,1,1,2) σ sg = fun j =>
      signInt (sg j)*progressionMask (σ.symm 0) (σ.symm 3) j := by
  have lookup (k : Fin 4) : (entries (0,1,1,2) k:ℤ)=
      (if k=0 then 0 else if k=3 then 2 else 1) := by
    fin_cases k <;> decide
  funext j
  have inverse (k : Fin 4) : σ j=k ↔ j=σ.symm k :=
    ⟨fun h => by rw [←h,σ.symm_apply_apply],fun h => by rw [h,σ.apply_symm_apply]⟩
  simp only [signed,lookup,inverse,progressionMask]

/-- With binary-part rank three, the only physical rank-three candidate is
the 1234 relation oriented by the exceptional row. The even coefficient
four is at the strict position. All signs and labels refer to the
original matrix. -/
theorem rank_three_binary_part_remaining {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3)
    (bRank : (binaryMatrix idx p).rank=3) :
    ∃ σ : Equiv.Perm (Fin 4), σ s=0 ∧
      (fun j => signRow ((valuationMatrix e idx).row p) j * remainingModel (σ j))∈
        LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  let M := valuationMatrix e idx
  have rk := le_antisymm rank (rank_of_physical_words he prim distinct sq π idx norm bound fit)
  obtain ⟨c,cn,K,cp⟩ := binary_rank_three_profiles he prim distinct sq π idx norm bound fit H rk bRank
  obtain ⟨g,σ,sg,gp,E⟩ := decompose c cn
  obtain ⟨t,T⟩ := index_of_profile cp
  let n := signed (catalogue t) σ sg
  have scale : (fun j => (c j:ℚ))=(g:ℚ) • (fun j => (n j:ℚ)) := by
    funext j
    change (c j:ℚ)=(g:ℚ)*(n j:ℚ)
    have hw := E j
    rw [←T] at hw
    exact_mod_cast hw
  have gn : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
  rw [scale] at K
  have K' := (LinearMap.ker M.mulVecLin).smul_mem_iff gn |>.mp K
  let swap := Equiv.swap (0:Fin 4) s
  let w (j : Fin 4) := signRow (M.row p) j * (signInt (sg j):ℚ)
  let signs (j : Fin 4) : Bool := decide (w (swap j)=1)
  have ws (j : Fin 4) : (signInt (signs j):ℚ)=w (swap j) := by
    have A : w (swap j)=1 ∨ w (swap j)= -1 := by
      unfold w signRow
      split <;> cases sg (swap j) <;> norm_num [signInt]
    rcases A with A|A <;> norm_num [signs,A,signInt]
  let v := oriented t (swap.trans σ) signs
  have ve (j : Fin 4) : v j=signRow (M.row p) (swap j) * (n (swap j):ℚ) := by
    dsimp [v,oriented,n]
    rw [ws]
    simp only [w,signed,Int.cast_mul,Int.cast_natCast]
    ring
  have swap0 : swap 0=s := Equiv.swap_apply_left 0 s
  have indices (j : Fin 4) : swap j=s ↔ j=0 :=
    ⟨fun H => swap.injective (H.trans swap0.symm),fun H => by rwa [H]⟩
  have original := congrFun (LinearMap.mem_ker.mp K') p
  change (∑ j, M.row p j * (n j:ℚ))=0 at original
  rw [←Equiv.sum_comp swap (fun j => M.row p j*(n j:ℚ))] at original
  have hsum : (∑ j : Fin 4, (if j=0 then (1:ℚ)/2 else 1)*v j)=0 := by
    rw [←original]
    apply Finset.sum_congr rfl
    intro j _
    rw [ve,exceptional_shape he prim sq π idx norm bound fit H (swap j)]
    simp only [M,indices,mul_assoc]
  have dot : v 0+2*(v 1+v 2+v 3)=0 := by
    simp only [Fin.sum_univ_four,if_true,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul] at hsum
    linarith only [hsum]
  have transport (m : Fin 4 → ℚ) (z : Bool) (τ : Equiv.Perm (Fin 4))
      (fv : ∀ j, v j=(signInt z:ℚ)*m (τ j)) :
      (fun j => signRow (M.row p) j*m ((swap.symm.trans τ) j))∈LinearMap.ker M.mulVecLin := by
    have Q : (fun j => (n j:ℚ))=(signInt z:ℚ) •
        (fun j => signRow (M.row p) j*m ((swap.symm.trans τ) j)) := by
      funext j
      have U := (ve (swap.symm j)).symm.trans (fv (swap.symm j))
      rw [swap.apply_symm_apply] at U
      change (n j:ℚ)=(signInt z:ℚ)*(signRow (M.row p) j*m (τ (swap.symm j)))
      have A : signRow (M.row p) j=1 ∨ signRow (M.row p) j= -1 := by
        unfold signRow
        split <;> simp
      rcases A with A|A <;> rw [A] at U ⊢ <;> linarith
    have nz : (signInt z:ℚ)≠0 := by cases z <;> norm_num [signInt]
    rw [Q] at K'
    exact (LinearMap.ker M.mulVecLin).smul_mem_iff nz |>.mp K'
  rcases oriented_catalogue t (swap.trans σ) signs dot with h|⟨m,z,τ,_,P⟩|⟨z,τ,T0,P⟩
  · have eq : n=signed (0,1,1,2) σ sg := congrArg (fun t => signed (catalogue t) σ sg) h
    rw [eq,progression_eq] at K'
    rcases progression_forms (σ.symm 0) (σ.symm 3) (σ.symm.injective.ne (by decide)) sg
      with ⟨o,k,F⟩|⟨o,k,F⟩
    · rw [F] at K'
      exact (corner_progression_not_in_kernel he distinct π idx norm bound fit o k _ _ _ K').elim
    · rw [F] at K'
      exact (edge_edge_progression_not_in_kernel he distinct π idx norm bound fit o k _ _ _ K').elim
  · exact (oriented_profile_excluded he prim distinct sq π idx norm bound fit H m
      (swap.symm.trans τ) (transport _ z τ P)).elim
  · refine ⟨swap.symm.trans τ,?_,transport _ z τ P⟩
    change τ (swap.symm s)=0
    have swapS : swap.symm s=0 := by
      apply swap.injective
      rw [swap.apply_symm_apply,swap0]
    rw [swapS,T0]

#print axioms rank_three_binary_part_remaining
end MagicSquareCenter.OneInteriorPhase

