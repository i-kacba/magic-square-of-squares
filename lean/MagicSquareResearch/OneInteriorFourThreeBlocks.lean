import MagicSquareResearch.OneInteriorPhase
import MagicSquareResearch.SquarefreeDenseBlocksGroup

/-! Exact Gaussian blocks for the exceptional-row oriented 1234 normal. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open GaussianWords PhaseRelations OneInteriorPhase
open SquarefreeDenseBlocks (digitWeight digitWeight_complement)

def digits : Matrix3 := ![![2,2,1],![2,2,2],![2,0,0],![1,0,2]]

def specialPart (P : G) (j : Fin 4) : G := if j=0 then P^3*star P else P^4

def word (P : G) (A : Fin 3 → G) (j : Fin 4) : G :=
  specialPart P j * value A (digits j)

private def selectDigit (s : Bool) (x : Digit) : Digit := if s then x else complement x

def orientedWord (s : Bool) (z : G) : G := if s then z else star z

private theorem flip_twice (s : Bool) (x : Digit) : selectDigit s (selectDigit s x)=x := by
  cases s <;> fin_cases x <;> decide

private theorem weight_select (s : Bool) (x : Digit) :
    digitWeight (selectDigit s x)=(if s then 1 else -1)*digitWeight x := by
  cases s <;> simp [selectDigit,digitWeight_complement]

private theorem weight_eq_sign (s : Bool) (x : Digit) :
    digitWeight (selectDigit s (complement x))= -digitWeight (selectDigit s x) := by
  rw [weight_select,weight_select,digitWeight_complement,mul_neg]

private theorem table : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, digitWeight (v j)*remainingModel j)=0 →
    ∃ t : Fin 3, v=(fun j => digits j t) ∨ v=(fun j => complement (digits j t)) := by
  decide +kernel

private theorem split_prod {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid T]
    (p : ι) (f : ι → T) : ∏ i, f i = f p * ∏ i : {i : ι // i≠p}, f i.val := by
  rw [←Finset.prod_subtype (Finset.univ.erase p) (by simp) f]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm

set_option maxHeartbeats 1000000 in
/-- Split the actual non-exceptional primes into three primitive coprime
blocks. The exceptional factor is kept separately, and the permutation
continues to refer to the physical columns. -/
theorem aggregate_original_words {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    {p : e.primeFactors} {s : Fin 4} (H : OneInterior idx p s) (rank : (valuationMatrix e idx).rank≤3)
    (bRank : (binaryMatrix idx p).rank=3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (A : Fin 3 → G),
      σ s=0 ∧ Blocks A ∧ (∀ t, (p:ℕ).Coprime (normZ (A t)).natAbs) ∧
      (e:ℤ)=((p:ℕ):ℤ)^2*total A ∧
      (∀ j, orientedWord (sg j) (columnWords π (fun i => e.factorization i) idx j) =
        word (π p) A (σ j)) := by
  classical
  obtain ⟨σ,hs,K⟩ := rank_three_binary_part_remaining he prim distinct sq π idx norm bound fit H rank bRank
  let M := valuationMatrix e idx
  let sg (j : Fin 4) : Bool := decide (0≤M p j)
  have sgn (j : Fin 4) : (if sg j then (1:ℚ) else -1)=signRow (M.row p) j := by
    by_cases h : 0≤M p j <;> simp [sg,h,signRow]
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  let R : RankTwoGroup.Rows (BinaryRows p) :=
    ⟨fun i => i.val.val,fun i => π i.val,fun i => e.factorization i.val,fun i => idx i.val,
      fun i => (hp i.val).1,fun i => by
        have := primitive_center_prime_mod_four (hp i.val).1 (hp i.val).2.1 prim sq
        omega,
      fun i => BinaryDepthPhase.depth_pos he i.val,fun i => norm i.val,
      fun _ _ h => Subtype.val_injective (Subtype.val_injective h),fun i => bound i.val⟩
  let D : Matrix3 := fun j t => selectDigit (sg j) (digits (σ j) t)
  have classify (i : BinaryRows p) : ∃ t : Fin 3,
      R.row i=(fun j => digitWeight (D j t)) ∨ R.row i= -(fun j => digitWeight (D j t)) := by
    choose d dW using fun j => BinaryDepthPhase.binary_weight (R.positive i) (H.binary i.val i.property j)
    let v (l : Fin 4) := selectDigit (sg (σ.symm l)) (d (σ.symm l))
    have O (l : Fin 4) : digitWeight (v l)=signRow (M.row p) (σ.symm l)*R.row i (σ.symm l) := by
      dsimp only [v]
      rw [weight_select,sgn]
      congr 1
      exact (dW _).symm
    obtain ⟨k,extreme⟩ := (row_extremal he prim sq π idx norm bound fit i.val).2
    have shape : ∃ k : Fin 4, ∀ l, l≠k → v l≠1 := by
      refine ⟨σ k,fun l ne vl => ?_⟩
      have neq : σ.symm l≠k := fun eq => ne (by rw [←eq,σ.apply_symm_apply])
      have P : |R.row i (σ.symm l)|=1 := extreme (σ.symm l) neq
      have E := O l
      rw [vl,show digitWeight 1=0 by norm_num [digitWeight]] at E
      have C : signRow (M.row p) (σ.symm l)≠0 := by unfold signRow; split <;> norm_num
      rw [(mul_eq_zero.mp E.symm).resolve_left C,abs_zero] at P
      norm_num at P
    have dot : ∑ l, digitWeight (v l)*remainingModel l=0 := by
      rw [←Equiv.sum_comp σ (fun l => digitWeight (v l)*remainingModel l)]
      have E := congrFun (LinearMap.mem_ker.mp K) i.val
      change (∑ j, R.row i j*(signRow (M.row p) j*remainingModel (σ j)))=0 at E
      rw [←E]
      apply Finset.sum_congr rfl
      intro j _
      rw [O,σ.symm_apply_apply]
      ring
    obtain ⟨t,W⟩ := table v shape dot
    have I (j : Fin 4) : d j=selectDigit (sg j) (v (σ j)) := by
      dsimp only [v]
      rw [σ.symm_apply_apply,flip_twice]
    refine ⟨t,?_⟩
    rcases W with E|E
    · left
      funext j
      change R.row i j=digitWeight (selectDigit (sg j) (digits (σ j) t))
      rw [show R.row i j=digitWeight (d j) from dW j,I j,E]
    · right
      funext j
      change R.row i j= -digitWeight (selectDigit (sg j) (digits (σ j) t))
      rw [show R.row i j=digitWeight (d j) from dW j,I j,E,weight_eq_sign]
  have low : 3≤(Matrix.of R.row).rank := bRank.ge
  obtain ⟨A,B,W⟩ := SquarefreeDenseBlocks.aggregate_three R D low classify
  let N := ∏ i : BinaryRows p, (i.val.val:ℕ)^e.factorization i.val
  have totalEq : total A=(N:ℤ) := by
    have HN := R.norm_word Finset.univ (fun _ => 0) 0
    rw [W 0,value_norm,R.norm_generator] at HN
    change (total A)^2=(N:ℤ)^2 at HN
    have pos : 0<total A := by
      unfold total
      exact mul_pos (mul_pos ((zero_lt_one.trans (B.big 0))) (zero_lt_one.trans (B.big 1)))
        (zero_lt_one.trans (B.big 2))
    have nonneg : 0≤(N:ℤ) := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp HN with h|h
    · exact h
    · linarith
  have cp : (p:ℕ).Coprime N := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact (Nat.coprime_pow_right_iff (BinaryDepthPhase.depth_pos he i.val) ..).mpr
      ((Nat.coprime_primes (hp p).1 (hp i.val).1).mpr
        (fun h => i.property (Subtype.val_injective h.symm)))
  have ct (t : Fin 3) : (p:ℕ).Coprime (normZ (A t)).natAbs := by
    apply cp.coprime_dvd_right
    have D' : (normZ (A t)).natAbs∣(total A).natAbs := by
      apply Int.natAbs_dvd_natAbs.mpr
      unfold total
      rw [←Fin.prod_univ_three (fun i : Fin 3 => normZ (A i))]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    simpa only [totalEq,Int.natAbs_natCast] using D'
  have eEq : (e:ℤ)=((p:ℕ):ℤ)^2*total A := by
    have E := Nat.prod_primeFactors_coe_pow_factorization he.ne'
    rw [split_prod p (fun i : e.primeFactors => (i:ℕ)^e.factorization i),H.depth] at E
    rw [totalEq]
    exact_mod_cast E
  have selected (j : Fin 4) :
      orientedWord (sg j) (TwoPrimeCenter.block (π p) (e.factorization p) (idx p j)) =
        specialPart (π p) (σ j) := by
    have hj : σ j=0 ↔ j=s :=
      ⟨fun h => σ.injective (h.trans hs.symm),fun h => h ▸ hs⟩
    have X := exceptional_shape he prim sq π idx norm bound fit H j
    change weight (e.factorization p) (idx p j) = (if j=s then (1:ℚ)/2 else 1)*signRow (M.row p) j at X
    rw [H.depth,←sgn] at X
    by_cases h : j=s
    · rw [if_pos h] at X
      have J := hj.mpr h
      cases c : sg j
      · have idx1 : idx p j=1 := by
          simp [c,weight] at X
          exact_mod_cast (show (idx p j:ℚ)=1 by linarith)
        simp [idx1,H.depth,J,TwoPrimeCenter.block,orientedWord,specialPart,star_mul,star_pow]
      · have idx3 : idx p j=3 := by
          simp [c,weight] at X
          exact_mod_cast (show (idx p j:ℚ)=3 by linarith)
        simp [idx3,H.depth,J,TwoPrimeCenter.block,orientedWord,specialPart]
    · rw [if_neg h] at X
      have J : σ j≠0 := fun h' => h (hj.mp h')
      cases c : sg j
      · have idx0 : idx p j=0 := by
          simp [c,weight] at X
          exact_mod_cast (show (idx p j:ℚ)=0 by linarith)
        simp [idx0,H.depth,J,TwoPrimeCenter.block,orientedWord,specialPart,star_pow]
      · have idx4 : idx p j=4 := by
          simp [c,weight] at X
          exact_mod_cast (show (idx p j:ℚ)=4 by linarith)
        simp [idx4,H.depth,J,TwoPrimeCenter.block,orientedWord,specialPart]
  refine ⟨σ,sg,A,hs,B,ct,eEq,fun j => ?_⟩
  have split : columnWords π (fun i => e.factorization i) idx j =
      TwoPrimeCenter.block (π p) (e.factorization p) (idx p j)*R.word Finset.univ j := by
    exact split_prod p (fun i => TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))
  rw [split,show ∀ x y, orientedWord (sg j) (x*y)=orientedWord (sg j) x*orientedWord (sg j) y by
    intro x y; cases sg j <;> simp [orientedWord,star_mul,mul_comm],selected,W]
  unfold word
  congr 1
  cases c : sg j
  · have eq : D j = fun i => complement (digits (σ j) i) := by funext i; simp [D,selectDigit,c]
    simp [eq,orientedWord,flip_value]
  · have eq : D j=digits (σ j) := by funext i; simp [D,selectDigit,c]
    simp [eq,orientedWord]

#print axioms aggregate_original_words
end MagicSquareCenter.OneInteriorFourThree

