import MagicSquareResearch.ThreePrimeCubedContentCorner
import MagicSquareResearch.ThreePrimeStageSixAxis

/-! Gaussian word data for the coupled axis inequalities at unequal block widths. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo StageFive Physical FullPrime ContentCensus
open Physical.Binary.ThreeBlock

/-- An ordering of the rows as the remaining prime, the exceptional prime,
and the prime whose indices differ in the comparison pair. -/
def axisOrder (o : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] o

structure Axis where
  deleted : Fin 4
  flips : Fin 3 → Bool
  i : Fin 3
  j : Fin 3
  k : Fin 3
  order : Fin 6
  sides : Fin 3 → Bool
  w : ℕ
  n : ℕ
  commonSide : Bool
  weighted : Bool
  sharp : Bool

private def Axis.index (t : Axis) (I : Indices) (j r : Fin 3) : ℕ :=
  CubedContent.sideExponent I (axisOrder t.order r) (retained t.deleted j) (t.flips j) (t.sides r)

private def Axis.width (t : Axis) (r : Fin 3) := 2*exponents (axisOrder t.order r)

def Axis.shape (t : Axis) (I : Indices) : Prop :=
  (t.i≠t.j ∧ t.i≠t.k ∧ t.j≠t.k) ∧
  (t.index I t.i 0=t.width 0 ∧ t.index I t.j 0=t.width 0) ∧
  (t.index I t.i 1=t.width 1 ∧ t.index I t.j 1=t.width 1) ∧
  (0 < t.index I t.k 1 ∧ t.index I t.k 1 < t.width 1) ∧
  (t.width 2=t.n+t.w ∧ t.index I t.i 2=(if t.commonSide then t.n+t.w else t.n) ∧
    t.index I t.j 2=(if t.commonSide then t.w else 0)) ∧
  (coefficient t.deleted t.i=(if t.weighted then 2 else 1) ∧ coefficient t.deleted t.j=1) ∧
  (if t.sharp then t.commonSide=true ∧ t.weighted=false ∧ 0<t.n else t.n=1)

instance (I : Indices) (t : Axis) : Decidable (t.shape I) := by
  unfold Axis.shape
  infer_instance

private def Axis.gen (t : Axis) (D : PrimeWords) (r : Fin 3) : G :=
  conjugate (t.sides r) (generators D (axisOrder t.order r))

private theorem flipBlock (z : G) (s : Bool) {n k : ℕ} (h : k≤n) :
    block (conjugate s z) n (if s then n-k else k)=block z n k := by
  cases s <;> simp [conjugate,block,Nat.sub_sub_self h,mul_comm]

private theorem oriented_axis (t : Axis) (D : PrimeWords) {I : Indices} (range : InRange I)
    (j : Fin 3) :
    oriented (words D I) t.deleted t.flips j =
      block (t.gen D 0) (t.width 0) (t.index I j 0) *
        block (t.gen D 1) (t.width 1) (t.index I j 1) *
        block (t.gen D 2) (t.width 2) (t.index I j 2) := by
  let l := retained t.deleted j
  let m (i : Fin 3) := if t.flips j then 2*exponents i-I l i else I l i
  let b (i : Fin 3) := block (generators D i) (2*exponents i) (m i)
  have bd (i : Fin 3) : m i≤2*exponents i := by
    have H := range l i
    dsimp [m]
    split <;> omega
  have B (r : Fin 3) : block (t.gen D r) (t.width r) (t.index I j r) = b (axisOrder t.order r) := by
    let i := axisOrder t.order r
    have index : t.index I j r = if t.sides r then 2*exponents i-m i else m i := by
      have H := range l i
      unfold Axis.index CubedContent.sideExponent
      cases hf : t.flips j <;> cases hs : t.sides r <;>
        simp [hf,hs,m,l,i,Nat.sub_sub_self H]
    rw [index]
    exact flipBlock _ _ (bd i)
  rw [B,B,B]
  have O : oriented (words D I) t.deleted t.flips j = b 0*b 1*b 2 := by
    have C (i : Fin 3) := conjugate_block (t.flips j) (generators D i) (range l i)
    unfold oriented words fullWord
    change conjugate (t.flips j) (block _ _ (I l 0)*block _ _ (I l 1)*block _ _ (I l 2))=_
    calc
      _ = conjugate (t.flips j) (block _ _ (I l 0)) *
          conjugate (t.flips j) (block _ _ (I l 1)) *
          conjugate (t.flips j) (block _ _ (I l 2)) := by
        cases t.flips j <;> simp [conjugate,star_mul] <;> ring
      _ = _ := by rw [C 0,C 1,C 2]
  rw [O]
  generalize t.order = o
  fin_cases o
  · rfl
  · change b 0*b 1*b 2=b 0*b 2*b 1; ac_rfl
  · change b 0*b 1*b 2=b 1*b 0*b 2; ac_rfl
  · change b 0*b 1*b 2=b 1*b 2*b 0; ac_rfl
  · change b 0*b 1*b 2=b 2*b 0*b 1; ac_rfl
  · change b 0*b 1*b 2=b 2*b 1*b 0; ac_rfl

private theorem rowPrime_eq (D : PrimeWords) (r : Fin 3) :
    normZ (generators D r) = rowPrime D r := by
  fin_cases r
  · exact D.na
  · exact D.nb
  · exact D.nc

private theorem rowPrime_prime (D : PrimeWords) (r : Fin 3) :
    (rowPrime D r).Prime := by
  fin_cases r
  · exact D.hp
  · exact D.hq
  · exact D.hr

private theorem rowPrime_odd (D : PrimeWords) (r : Fin 3) : rowPrime D r %2=1 := by
  fin_cases r
  · exact D.po
  · exact D.qo
  · exact D.ro

private theorem rowPrime_ne (D : PrimeWords) {a b : Fin 3} (ne : a≠b) :
    rowPrime D a≠rowPrime D b := by
  fin_cases a <;> fin_cases b <;>
    first | contradiction | exact D.pq | exact D.pr | exact D.qr |
      exact D.pq.symm | exact D.pr.symm | exact D.qr.symm

private theorem order_injective (o : Fin 6) : Function.Injective (axisOrder o) := by
  fin_cases o <;> decide

private theorem pair_square (A β C : G) (a b w n : ℕ) (s : Bool) (bp : 0<b) :
    (A^a*β^b*((StageTwo.side C s)^w*C^n))^2 = common A β C (2*a) (2*b-2) (2*w) s*(C^n)^2 ∧
    (A^a*β^b*((StageTwo.side C s)^w*(star C)^n))^2 =
      common A β C (2*a) (2*b-2) (2*w) s*star ((C^n)^2) := by
  have E : 2*b-2+2=2*b := by omega
  constructor <;> simp only [common,E,star_pow] <;>
    simp only [mul_pow,←pow_mul,Nat.mul_comm] <;> ring

/-- The witness supplies only integers and row/column choices. Its Gaussian
factorizations are recovered from the original profile. -/
theorem Axis.inequality (t : Axis) (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (valid : t.shape I) :
    let b := rowPrime D (axisOrder t.order 1)
    let c := rowPrime D (axisOrder t.order 2)
    if t.sharp then (b:ℤ)^4 < 2*(c:ℤ)^t.n
    else (if t.weighted then (b:ℤ) else (b:ℤ)^2) < c := by
  obtain ⟨⟨ij,ik,jk⟩,⟨ai,aj⟩,⟨bi,bj⟩,⟨kl,kh⟩,⟨cw,ci,cj⟩,⟨wi,wj⟩,more⟩ := valid
  let a := rowPrime D (axisOrder t.order 0)
  let b := rowPrime D (axisOrder t.order 1)
  let c := rowPrime D (axisOrder t.order 2)
  let A := t.gen D 0
  let B := t.gen D 1
  let C := t.gen D 2
  let V := oriented (words D I) t.deleted t.flips
  have norm (r : Fin 3) : normZ (t.gen D r)=rowPrime D (axisOrder t.order r) :=
    (conjugate_norm' _ _).trans (rowPrime_eq D _)
  have bp : 0<t.width 1 := by
    have pos : ∀ i, 0<exponents i := by decide
    dsimp [Axis.width]
    have := pos (axisOrder t.order 1)
    omega
  have gamma (e : Bool) :
      block C (t.n+t.w) (if e then (if t.commonSide then t.n+t.w else t.n)
        else (if t.commonSide then t.w else 0)) =
      (StageTwo.side C t.commonSide)^t.w * (if e then C else star C)^t.n := by
    cases e <;> cases h : t.commonSide <;>
      simp [h,StageTwo.side,block,pow_add,Nat.add_sub_cancel_left,Nat.add_sub_cancel_right] <;> ring
  have vi : V t.i = A^(t.width 0)*B^(t.width 1)*((StageTwo.side C t.commonSide)^t.w*C^t.n) := by
    dsimp only [V]
    rw [oriented_axis t D range,ai,bi,ci,cw]
    simp only [block,Nat.sub_self,pow_zero,mul_one] at ⊢
    have E := gamma true
    simp only [if_true] at E
    simpa only [block] using congrArg (fun z => A^(t.width 0)*B^(t.width 1)*z) E
  have vj : V t.j = A^(t.width 0)*B^(t.width 1)*((StageTwo.side C t.commonSide)^t.w*(star C)^t.n) := by
    dsimp only [V]
    rw [oriented_axis t D range,aj,bj,cj,cw]
    simp only [block,Nat.sub_self,pow_zero,mul_one] at ⊢
    have E := gamma false
    simp only [Bool.false_eq_true,if_false] at E
    simpa only [block] using congrArg (fun z => A^(t.width 0)*B^(t.width 1)*z) E
  have vk : B*star B∣V t.k := by
    dsimp only [V]
    rw [oriented_axis t D range]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
  obtain ⟨hs,ht⟩ := pair_square A B C (t.width 0) (t.width 1) t.w t.n t.commonSide bp
  have eqi := (congrArg (fun z : G => z^2) vi).trans hs
  have eqj := (congrArg (fun z : G => z^2) vj).trans ht
  have ab : b≠a := rowPrime_ne D (fun e => (by decide : (1:Fin 3)≠0) (order_injective _ e))
  have bc : b≠c := rowPrime_ne D (fun e => (by decide : (1:Fin 3)≠2) (order_injective _ e))
  have ha : a.Prime := rowPrime_prime D _
  have hb : b.Prime := rowPrime_prime D _
  have hc : c.Prime := rowPrime_prime D _
  have bo : b%2=1 := rowPrime_odd D _
  have co : c%2=1 := rowPrime_odd D _
  change if t.sharp then (b:ℤ)^4<2*(c:ℤ)^t.n else (if t.weighted then (b:ℤ) else (b:ℤ)^2)<c
  by_cases sharp : t.sharp=true
  · simp only [sharp,if_true] at more ⊢
    rw [more.1] at eqi eqj
    rw [more.2.1,show (if false then (2:ℤ) else 1)=1 by decide] at wi
    exact StageSix.sharp_axis ha hb hc ab bc bo co (norm 0) (norm 1) (norm 2) L
      t.deleted t.flips t.i t.j t.k ij ik jk _ _ _ _ more.2.2 eqi eqj vk wi wj
  · simp only [sharp,if_false] at more ⊢
    rw [more,pow_one] at eqi eqj
    exact coupled_level_two ha hb hc ab bc bo co (norm 0) (norm 1) (norm 2) L
      t.deleted t.flips t.i t.j t.k ij ik jk _ _ _ t.commonSide t.weighted eqi eqj vk wi wj

#print axioms Axis.inequality
end ThreePrimeResidual.CubedContent
