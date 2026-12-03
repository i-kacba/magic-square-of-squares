import MagicSquareResearch.Circle3721Chart
import MagicSquareResearch.Circle289TwistChart

/-! Computable square masks on small prime powers and the three squarefree supports. -/
namespace Circle3721
open MagicSquareCircle289Twist (products mem_products)

private def bits {N : ℕ} (a : ZMod N) (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => 2^(a+k*(t:ZMod N)^2).val ||| bits a k ts

private theorem bit_mem {N : ℕ} (a : ZMod N) (k t : ℕ) {ts : List ℕ} (h : t∈ts) :
    (bits a k ts).testBit (a+k*(t:ZMod N)^2).val = true := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    rw [bits,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|e
    · simp
    · simp [ih e]

private theorem covers_bits {N : ℕ} [NeZero N] (a : ZMod N) (k : ℕ) :
    Covers N a k (bits a k (List.range N)) := by
  intro t
  simpa only [ZMod.natCast_zmod_val] using
    bit_mem a k t.val (List.mem_range.mpr t.val_lt)

def autoMasks (N : ℕ) [NeZero N] (D : ℤ) : Masks N where
  plain := fun k => bits (0:ZMod N) k (List.range N)
  first := fun k => bits (1296*D:ZMod N) k (List.range N)
  second := fun k => bits (625*D:ZMod N) k (List.range N)
  infinity := ((List.range N).filter (fun t => !t.Coprime N)).map (fun (t : ℕ) => (t:ZMod N)^2)

theorem small_sieve {p e : ℕ} (hp : Nat.Prime p) (ep : 0<e) [NeZero (p^e)]
    {D : ℤ} {k j l : ℕ} (row : IntegralRow D k j l) :
    possible (autoMasks (p^e) D) D k j l = true := by
  apply chart_sieve hp ep _ row (covers_bits 0 k) (covers_bits 0 j) (covers_bits 0 l)
    (covers_bits _ j) (covers_bits _ l)
  intro t ht
  apply List.mem_map.mpr
  refine ⟨t.val,List.mem_filter.mpr ⟨List.mem_range.mpr t.val_lt,by simp [ht]⟩,?_⟩
  rw [ZMod.natCast_zmod_val]

def firstPrimes (q : List ℕ) := [2,3,5]++q
def secondPrimes (q : List ℕ) := [2,3,11,61]++q
def thirdPrimes (q : List ℕ) := [5,11,61]++q

theorem member {n C : ℕ} {ps : List ℕ} (hs : Squarefree n) (dv : n∣C)
    (hp : ∀ p ∈ ps, Nat.Prime p) (h : C ∣ ps.prod^6) : n∈products ps :=
  mem_products hp ((hs.dvd_pow_iff_dvd (by decide : (6:ℕ)≠0)).mp (dv.trans h))

end Circle3721
