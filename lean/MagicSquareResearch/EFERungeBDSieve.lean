import MagicSquareResearch.EFERungeBDTests
import MagicSquareResearch.EFERungeBDPrimeData

/-! Finite boundary sieve. The factor lists are verified by the kernel. -/
namespace ThreePrimeResidual.EFERungeBD
open FullPrime EFEFullPrime

def valueMass (d s t v : Bool) : ℕ :=
  mass (functionTerms d (signed s 1) (signed t 1) (signed v 1))

def valueAtOne (d s t v : Bool) : ℤ :=
  2*((half d (signed s 1) (signed t 1) (signed v 1)).map fun m => m.2.2).sum

def testValue (d s t v : Bool) (j : Fin 49) : ℤ :=
  valueAtOne d s t v + 64*((j.val : ℤ)-24)

def certificate (d s t v : Bool) (j : Fin 49) : Bool × List ℕ :=
  match d,s,t,v with
  | false,false,false,false => match j.val with
    | 21 => (false, [2, 2, 2, 5, 953])
    | 22 => (false, [2, 2, 2, 41, 53])
    | 23 => (false, [2, 2, 2, 5, 11, 11])
    | 24 => (false, [2, 2, 2, 61])
    | 25 => (false, [2, 2, 2, 541])
    | 26 => (false, [2, 2, 2, 5, 409])
    | _ => (false, [])
  | false,false,false,true => match j.val with
    | 23 => (false, [2, 2, 2, 29, 37])
    | 24 => (false, [2, 2, 2, 5, 29])
    | 25 => (false, [2, 2, 2, 241])
    | 26 => (false, [2, 2, 2, 1361])
    | 27 => (false, [2, 2, 2, 5, 701])
    | _ => (false, [])
  | false,false,true,false => match j.val with
    | 22 => (false, [2, 2, 2, 5, 233])
    | 23 => (false, [2, 2, 2, 173])
    | 24 => (false, [2, 2, 2, 5, 41])
    | 25 => (false, [2, 2, 2, 13, 97])
    | 26 => (false, [2, 2, 2, 13, 257])
    | 27 => (false, [2, 2, 2, 5, 1289])
    | _ => (false, [])
  | false,false,true,true => match j.val with
    | 22 => (false, [2, 2, 2, 11, 11, 41])
    | 23 => (false, [2, 2, 2, 5, 461])
    | 24 => (false, [2, 2, 2, 673])
    | 25 => (false, [2, 2, 2, 5, 13])
    | 26 => (false, [2, 2, 2, 13, 37])
    | 27 => (false, [2, 2, 2, 17, 113])
    | _ => (false, [])
  | false,true,false,false => match j.val with
    | 22 => (false, [2, 2, 3, 3, 3, 3, 89])
    | 23 => (false, [2, 2, 3, 7, 7, 19])
    | 24 => (true, [2, 3, 131, 11287])
    | 25 => (false, [2, 2, 3, 5, 7])
    | 26 => (false, [2, 2, 3, 13, 47])
    | _ => (false, [])
  | false,true,false,true => match j.val with
    | 22 => (false, [2, 2, 3, 3, 5, 53])
    | 23 => (false, [2, 2, 3, 7, 13])
    | 24 => (false, [2, 2, 11, 19])
    | 25 => (false, [2, 2, 3, 17, 43])
    | 26 => (true, [2, 11, 31, 397, 1889])
    | _ => (false, [])
  | false,true,true,false => match j.val with
    | 22 => (false, [2, 2, 3, 13, 31])
    | 23 => (false, [2, 2, 7])
    | 24 => (true, [2, 47, 76001])
    | 25 => (false, [2, 2, 3, 5, 13, 19])
    | 26 => (false, [2, 2, 89, 97])
    | _ => (false, [])
  | false,true,true,true => match j.val with
    | 23 => (false, [2, 2, 3, 3, 11, 107])
    | 24 => (true, [2, 1723, 97283])
    | 25 => (false, [2, 2, 5, 7, 43])
    | 26 => (false, [2, 2, 3, 11])
    | 27 => (false, [2, 2, 3, 7, 29])
    | 28 => (false, [2, 2, 53, 61])
    | _ => (false, [])
  | true,false,false,false => match j.val with
    | 18 => (false, [11, 41, 227])
    | 19 => (false, [3, 3, 5857])
    | 20 => (false, [19433])
    | 21 => (false, [43, 59])
    | 22 => (true, [2, 2, 1337209])
    | 23 => (false, [11, 1627])
    | 24 => (false, [50153])
    | 25 => (false, [3, 3, 3, 3659])
    | _ => (false, [])
  | true,false,false,true => match j.val with
    | 13 => (false, [71, 7457])
    | 14 => (false, [398887])
    | 15 => (false, [7, 89, 457])
    | 16 => (false, [41, 47, 97])
    | 17 => (false, [7, 15073])
    | 18 => (false, [40487])
    | 19 => (false, [31, 263])
    | 20 => (false, [17, 2377])
    | 21 => (false, [23, 2447])
    | 22 => (false, [7, 31, 257])
    | 23 => (false, [38873])
    | 24 => (false, [7, 17, 47])
    | 25 => (false, [44071])
    | 26 => (false, [110119])
    | 27 => (false, [167, 1153])
    | 28 => (false, [291367])
    | 29 => (true, [2, 2, 17, 97, 1249, 5273])
    | _ => (false, [])
  | true,false,true,false => match j.val with
    | 16 => (false, [19, 6803])
    | 17 => (true, [2, 2, 17, 20380777])
    | 18 => (false, [3, 3, 11, 17, 19])
    | 19 => (false, [41, 193])
    | 20 => (false, [233])
    | 21 => (false, [3, 3, 3, 331])
    | 22 => (true, [2, 2, 81417209])
    | 23 => (false, [17, 4441])
    | 24 => (false, [3, 3, 3, 11, 449])
    | _ => (false, [])
  | true,false,true,true => match j.val with
    | 12 => (false, [41, 11471])
    | 13 => (false, [17, 20407])
    | 14 => (false, [7, 34273])
    | 15 => (false, [149287])
    | 16 => (false, [7, 71, 151])
    | 17 => (false, [17191])
    | 18 => (false, [24281])
    | 19 => (false, [49369])
    | 20 => (false, [58073])
    | 21 => (false, [7, 23, 313])
    | 22 => (false, [113, 233])
    | 23 => (false, [7, 2017])
    | 24 => (false, [70951])
    | 25 => (false, [144167])
    | 26 => (false, [17, 13751])
    | 27 => (false, [339751])
    | 28 => (false, [7, 7, 9431])
    | _ => (false, [])
  | true,true,false,false => match j.val with
    | 22 => (false, [54311])
    | 23 => (false, [17959])
    | 24 => (false, [7, 7, 41])
    | 25 => (false, [7, 17, 47])
    | 26 => (false, [7207])
    | 27 => (false, [151, 241])
    | _ => (false, [])
  | true,true,false,true => match j.val with
    | 14 => (false, [17, 233, 241])
    | 15 => (false, [3, 262051])
    | 16 => (false, [3, 97, 2179])
    | 17 => (false, [498409])
    | 18 => (false, [3, 7, 7, 2579])
    | 19 => (false, [3, 3, 30689])
    | 20 => (false, [11, 43, 401])
    | 21 => (false, [3, 3, 3, 19, 233])
    | 22 => (false, [3, 11, 1993])
    | 23 => (false, [28393])
    | 24 => (false, [3, 2467])
    | 25 => (false, [3, 7, 7, 19])
    | 26 => (false, [17, 857])
    | 27 => (false, [3, 14243])
    | 28 => (false, [3, 3, 9697])
    | 29 => (false, [148201])
    | 30 => (false, [3, 3, 25057])
    | 31 => (false, [3, 11, 17, 569])
    | 32 => (false, [7, 7, 8761])
    | 33 => (false, [3, 11, 11, 1531])
    | 34 => (false, [3, 337, 691])
    | 35 => (false, [227, 3779])
    | 36 => (false, [3, 344483])
    | _ => (false, [])
  | true,true,true,false => match j.val with
    | 21 => (false, [151, 241])
    | 22 => (false, [7207])
    | 23 => (false, [7, 17, 47])
    | 24 => (false, [7, 7, 41])
    | 25 => (false, [17959])
    | 26 => (false, [54311])
    | _ => (false, [])
  | true,true,true,true => match j.val with
    | 12 => (false, [3, 344483])
    | 13 => (false, [227, 3779])
    | 14 => (false, [3, 337, 691])
    | 15 => (false, [3, 11, 11, 1531])
    | 16 => (false, [7, 7, 8761])
    | 17 => (false, [3, 11, 17, 569])
    | 18 => (false, [3, 3, 25057])
    | 19 => (false, [148201])
    | 20 => (false, [3, 3, 9697])
    | 21 => (false, [3, 14243])
    | 22 => (false, [17, 857])
    | 23 => (false, [3, 7, 7, 19])
    | 24 => (false, [3, 2467])
    | 25 => (false, [28393])
    | 26 => (false, [3, 11, 1993])
    | 27 => (false, [3, 3, 3, 19, 233])
    | 28 => (false, [11, 43, 401])
    | 29 => (false, [3, 3, 30689])
    | 30 => (false, [3, 7, 7, 2579])
    | 31 => (false, [498409])
    | 32 => (false, [3, 97, 2179])
    | 33 => (false, [3, 262051])
    | 34 => (false, [17, 233, 241])
    | _ => (false, [])


def certified (d s t v : Bool) (j : Fin 49) : Prop :=
  let (useR,L) := certificate d s t v j
  let w := testValue d s t v j
  let n := if useR then rTest d s t v w else pTest d s t v w
  w.natAbs ≤ valueMass d s t v →
    L.prod = n.natAbs ∧ (∀ q ∈ L, q ∈ knownPrimes) ∧ (∀ q ∈ L, q%4=1 → L.count q ≤ 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem all_certified (d s t v : Bool) (j : Fin 49) : certified d s t v j := by
  unfold certified
  cases d <;> cases s <;> cases t <;> cases v <;> revert j <;> decide +kernel

theorem value_at_one_bound (d s t v : Bool) : (valueAtOne d s t v).natAbs ≤ 738 := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem no_boundary_pair (d s t v : Bool) {w : ℤ} {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pm : p%4=1) (rm : r%4=1)
    (m : w.natAbs ≤ valueMass d s t v) (c : (64:ℤ) ∣ w-valueAtOne d s t v)
    (P : (p:ℤ)^2 ∣ pTest d s t v w) (R : (r:ℤ)^2 ∣ rTest d s t v w) : False := by
  obtain ⟨k,hk⟩ := c
  have bm : w.natAbs ≤ 738 := m.trans (by
    cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel)
  have bc := value_at_one_bound d s t v
  have kw : -24 ≤ k ∧ k ≤ 24 := by omega
  let j : Fin 49 := ⟨(k+24).toNat, by omega⟩
  have e : testValue d s t v j = w := by
    unfold testValue
    dsimp [j]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ k+24)]
    omega
  have C := all_certified d s t v j
  unfold certified at C
  rw [e] at C
  cases h : certificate d s t v j with
  | mk isR L =>
      simp only [h] at C
      cases isR
      · exact reject_square hp pm L (C m).1 (fun q hq => known_prime q ((C m).2.1 q hq)) (C m).2.2 P
      · exact reject_square hr rm L (C m).1 (fun q hq => known_prime q ((C m).2.1 q hq)) (C m).2.2 R

#print axioms no_boundary_pair

end ThreePrimeResidual.EFERungeBD

