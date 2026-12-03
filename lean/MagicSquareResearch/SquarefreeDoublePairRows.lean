import MagicSquareResearch.SquarefreeDenseBlocks
import MagicSquareResearch.ThreeBlockBinaryOrbit
import MagicSquareResearch.ThreePrimeBinaryPartition
import MagicSquareResearch.ThreePrimeBinarySquare
import MagicSquareResearch.ThreePrimeBinaryCornerSquare
import MagicSquareResearch.ThreePrimeBinaryCornerMixed
import MagicSquareResearch.ThreePrimeBinaryEdgeSquare
import MagicSquareResearch.BinaryTraceDescentIdealClasses

/-! The four rows of the 1:1:2:2 normal and the three-row binary reduction. -/
namespace MagicSquareCenter.SquarefreeDoublePair

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary
open MagicSquareCenter.GaussianWords (weight row_extremal)
open SquarefreeDenseBlocks (digitWeight digitWeight_complement polarity aggregate_three)

/-- The columns are in sorted weight order. The first two row types each
have one balanced digit, and the last two are fully extreme. -/
def pattern : Fin 4 → Fin 4 → Digit := ![![2,2,2,2],![2,2,0,0],![0,1,2,0],![1,0,0,2]]

def profile (j : Fin 4) : ℚ := if j.val<2 then 1 else 2

def coefficient (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) : ℚ :=
  polarity (sg j)*profile (σ j)

private def orient (s : Bool) (d : Digit) : Digit := if s then d else complement d

private theorem orient_twice (s : Bool) (d : Digit) : orient s (orient s d)=d := by
  cases s <;> fin_cases d <;> decide

private theorem oriented_weight (s : Bool) (d : Digit) :
    digitWeight (orient s d)=polarity s*digitWeight d := by
  cases s <;> simp [orient,polarity,digitWeight_complement]

theorem profile_rows : ∀ v : Fin 4 → Digit,
    (∃ o : Fin 4, ∀ j, j≠o → v j≠1) → (∑ j, profile j*digitWeight (v j))=0 →
    ∃ t : Fin 4, v=(fun j => pattern j t) ∨ v=(fun j => complement (pattern j t)) := by
  decide +kernel

/-- Orbit witness after omitting row type `o` and selecting the unordered
pair of sorted columns assigned to the physical corners. -/
def certificate (o i j : Fin 4) : Fin 28 × Fin 24 :=
  let pair := (min i.val j.val,max i.val j.val)
  match o.val,pair with
  | 0,(0,1) => (16,19)
  | 0,(0,2) => (15,18)
  | 0,(0,3) => (17,18)
  | 0,(1,2) => (15,22)
  | 0,(1,3) => (17,22)
  | 0,_ => (14,18)
  | 1,(0,1) => (16,16)
  | 1,(0,2) => (17,21)
  | 1,(0,3) => (15,21)
  | 1,(1,2) => (17,17)
  | 1,(1,3) => (15,17)
  | 1,_ => (14,17)
  | 2,(0,1) => (27,15)
  | 2,(0,2) => (24,23)
  | 2,(0,3) => (20,13)
  | 2,(1,2) => (20,21)
  | 2,(1,3) => (24,14)
  | 2,_ => (18,13)
  | _,(0,1) => (27,14)
  | _,(0,2) => (20,20)
  | _,(0,3) => (24,15)
  | _,(1,2) => (24,22)
  | _,(1,3) => (20,12)
  | _,_ => (18,12)

def reduced (o : Fin 4) (σ : Equiv.Perm (Fin 4)) : Matrix3 :=
  fun j t => pattern (σ j) (o.succAbove t)

set_option maxRecDepth 8192 in
private theorem table : ∀ o i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    let cert := certificate o i j
    let pos (v : Fin 4) := index (fun t : Fin 3 => pattern v (o.succAbove t))
    (pairKey (pos i) (pos j),pairKey (pos k) (pos l))=
      signature (fun m => index (named cert.1 cert.2 m)) := by
  intro o
  fin_cases o <;> decide +kernel

theorem certificate_signature (o : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    signature (fun j => index (reduced o σ j))=
      signature (fun j => index (named (certificate o (σ 0) (σ 1)).1 (certificate o (σ 0) (σ 1)).2 j)) :=
  table o (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

private theorem reduced_excluded {A : Fin 3 → G} (B : Blocks A) (o : Fin 4)
    (σ : Equiv.Perm (Fin 4)) {m a b : ℤ} (distinct : (grid m a b).Injective2)
    (fit : ∀ j, |offset (value A (reduced o σ j))|=|directions a b j|) : False := by
  let cert := certificate o (σ 0) (σ 1)
  have S : ThreeBlock.Aligned A (reduced o σ) a b := fit
  have K := certificate_signature o σ
  obtain ⟨n,h,_,F⟩ := ThreeBlock.named_fit S ⟨cert.1,cert.2,K⟩
  have B' := reordered_blocks B h
  have mem := class_in_four B' distinct F
  have choices : n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by simpa [remaining] using mem
  rcases choices with h|h|h|h
  · exact two_full_corner_excluded B' distinct (h ▸ F)
  · exact corner_mixed_excluded B' distinct (h ▸ F)
  · exact two_full_edge_excluded B' distinct (h ▸ F)
  · exact Last.Composite.excluded_by_cubic_descent B' distinct (h ▸ F)

def rowVector (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (t : Fin 4) : Fin 4 → ℚ :=
  fun j => digitWeight (orient (sg j) (pattern (σ j) t))

/-- For the physical 1:1:2:2 normal, rank three forces all four projective
row types. Any missing type would give an excluded three-block fit. -/
theorem four_rows_required {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (rank : 3≤(Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).rank)
    (K : coefficient σ sg ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin) :
    ∀ t : Fin 4, ∃ i : e.primeFactors,
      (fun j => weight (e.factorization i) (idx i j)) = rowVector σ sg t ∨
      (fun j => weight (e.factorization i) (idx i j)) = -(rowVector σ sg t) := by
  classical
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at K
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have one (i : e.primeFactors) : e.factorization i=1 :=
    Nat.factorization_eq_one_of_squarefree sf (hp i).1 (hp i).2.1
  let R : RankTwoGroup.Rows e.primeFactors :=
    ⟨Subtype.val,π,fun i => e.factorization i,idx,fun i => (hp i).1,fun i => by
      have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
      omega,
      fun i => by rw [one]; decide,norm,Subtype.val_injective,bound⟩
  have classify (i : e.primeFactors) : ∃ t : Fin 4,
      R.row i=rowVector σ sg t ∨ R.row i= -(rowVector σ sg t) := by
    let d (j : Fin 4) : Digit := ⟨idx i j, by have H := bound i j; rw [one i] at H; omega⟩
    have dW (j : Fin 4) : digitWeight (d j)=R.row i j := by
      simp [d,digitWeight,R,RankTwoGroup.Rows.row,one]
    let v (l : Fin 4) := orient (sg (σ.symm l)) (d (σ.symm l))
    have O (l : Fin 4) : digitWeight (v l)=polarity (sg (σ.symm l))*R.row i (σ.symm l) := by
      dsimp only [v]
      rw [oriented_weight,dW]
    have zero : ∑ l, profile l*digitWeight (v l)=0 := by
      rw [←Equiv.sum_comp σ (fun l => profile l*digitWeight (v l))]
      have E := congrFun K i
      change (∑ j, R.row i j*coefficient σ sg j)=0 at E
      simpa only [O,Equiv.symm_apply_apply,coefficient,mul_assoc,mul_left_comm,mul_comm] using E
    obtain ⟨o,extremal⟩ := (row_extremal he prim sq π idx norm bound fit i).2
    have shape : ∃ o : Fin 4, ∀ l, l≠o → v l≠1 := by
      refine ⟨σ o,?_⟩
      intro l ne bal
      have N : σ.symm l≠o := fun E => ne (by rw [←E,σ.apply_symm_apply])
      have E := O l
      rw [bal,show digitWeight 1=0 by norm_num [digitWeight]] at E
      have sg0 : polarity (sg (σ.symm l))≠0 := by cases sg (σ.symm l) <;> norm_num [polarity]
      have Z : R.row i (σ.symm l)=0 := (mul_eq_zero.mp E.symm).resolve_left sg0
      have H : |R.row i (σ.symm l)|=1 := extremal (σ.symm l) N
      rw [Z,abs_zero] at H
      norm_num at H
    obtain ⟨t,P⟩ := profile_rows v shape zero
    have I (j : Fin 4) : d j=orient (sg j) (v (σ j)) := by
      dsimp only [v]
      rw [σ.symm_apply_apply,orient_twice]
    refine ⟨t,?_⟩
    rcases P with pos|neg
    · left
      funext j
      change R.row i j=digitWeight (orient (sg j) (pattern (σ j) t))
      rw [←dW j,I j,pos]
    · right
      funext j
      change R.row i j= -digitWeight (orient (sg j) (pattern (σ j) t))
      rw [←dW j,I j,neg,oriented_weight,oriented_weight,digitWeight_complement,mul_neg]
  by_cases all : ∀ t : Fin 4, ∃ i, R.row i=rowVector σ sg t ∨ R.row i= -(rowVector σ sg t)
  · exact all
  · exfalso
    push Not at all
    obtain ⟨o,absent⟩ := all
    let M : Matrix3 := fun j t => orient (sg j) (reduced o σ j t)
    have restrict (i : e.primeFactors) : ∃ t : Fin 3,
        R.row i=(fun j => digitWeight (M j t)) ∨ R.row i= -(fun j => digitWeight (M j t)) := by
      obtain ⟨t,H⟩ := classify i
      have ne : t≠o := by
        rintro rfl
        rcases H with H|H
        · exact (absent i).1 H
        · exact (absent i).2 H
      obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨u,H⟩
    obtain ⟨A,B,W⟩ := aggregate_three R M rank restrict
    have fit' (j : Fin 4) : |offset (value A (reduced o σ j))|=|directions a b j| := by
      have H : |offset (value A (M j))|=|directions a b j| := by rw [←W]; exact fit j
      cases h : sg j with
      | false =>
        change |offset (value A (fun t => orient (sg j) (reduced o σ j t)))|=_ at H
        simp only [h,orient,Bool.false_eq_true,if_false] at H
        rw [flip_value] at H
        simpa [offset,←star_pow,Zsqrtd.im_star] using H
      | true => simpa [M,orient,h] using H
    exact reduced_excluded B o σ distinct fit'

#print axioms profile_rows
#print axioms certificate_signature
#print axioms four_rows_required
end MagicSquareCenter.SquarefreeDoublePair
