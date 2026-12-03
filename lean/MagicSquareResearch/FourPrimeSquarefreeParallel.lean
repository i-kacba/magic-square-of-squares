import MagicSquareResearch.FourPrimeSquarefreeSquare

/-! Height bounds for proportional prime rows, including a common exceptional column. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime
open MagicSquareCenter

def ParallelRows (M : Signature) (i k : Fin 4) :=
  ∃ b : Bool, ∀ j, M j k = if b then M j i else complement (M j i)

/-- Two proportional prime rows may be merged on their common extreme
columns. The conclusion distinguishes the full pair from a shared star. -/
theorem parallel_pair {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {i k : Fin 4} (ne : i≠k) (parallel : ParallelRows M i k) :
    ((∀ j, M j i≠1) ∧ ((p i:ℤ)*p k)^2 < e) ∨
    ∃ o, M o i=1 ∧ M o k=1 ∧ (∀ j, M j i=1 → j=o) ∧
      ((p i:ℤ)*p k)^4 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
  obtain ⟨b,R⟩ := parallel
  let s := fun l => if l=k then b else true
  let f := fun j => decide (M j i=2)
  have orient (v : Col) (z : Bool) (l : Fin 4) : oriented z v l = if z then v l else complement (v l) := by
    cases z <;> rfl
  have pair (d : Digit) (b : Bool) (h : d≠1) :
      let t := if b then d else complement d
      2≤exponent b (if decide (d=2) then t else complement t) :=
    (by decide : ∀ (d : Digit) (b : Bool), d≠1 →
      let t := if b then d else complement d
      2≤exponent b (if decide (d=2) then t else complement t)) d b h
  have works (j : Fin 4) (full : M j i≠1) (l) (mem : l∈({i,k}:Finset (Fin 4))) :
      2≤exponent (s l) (oriented (f j) (M j) l) := by
    rcases Finset.mem_insert.mp mem with rfl|mem
    · simpa only [s,if_neg ne,orient,f,if_true] using pair (M j l) true full
    · obtain rfl := Finset.mem_singleton.mp mem
      simpa only [s,if_pos rfl,orient,f,R j] using pair (M j i) b full
  by_cases exc : ∃ j, M j i=1
  · obtain ⟨o,h⟩ := exc
    have unique (j) (hj : M j i=1) := unique_in_row H A prim S i j o hj h
    have away : ∀ o t, retained o t≠o := by decide
    have full (t) : M (retained o t) i≠1 := fun hj => away o t (unique _ hj)
    let T : Finset (Fin 4) := {i,k}
    have ht := triple_content H A S distinct o (fun t => f (retained o t)) s
      (fun l => if l∈T then 2 else 0)
      (by intro t l; split_ifs with m; exact works _ (full t) l m; exact Nat.zero_le _)
    have hk : M o k=1 := by rw [R,h]; cases b <;> decide
    refine Or.inr ⟨o,h,hk,unique,?_⟩
    have bound : ((∏ l ∈ T, (p l:ℤ))^2)^2 < (if o.val<2 then 2 else 3)*(e:ℤ)^2 := by
      simpa [Finset.prod_ite,←Finset.prod_pow] using ht
    simpa [T,ne,←pow_mul] using bound
  · have full (j) : M j i≠1 := fun h => exc ⟨j,h⟩
    refine Or.inl ⟨full,?_⟩
    simpa [ne] using aligned_full_rows H A S distinct f s {i,k} (fun j => works j (full j))

#print axioms parallel_pair
end ThreePrimeResidual.Physical.Binary.FourPrime
