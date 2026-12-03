import MagicSquareResearch.Circle34225OtherCoordinates
import MagicSquareResearch.Circle34225OtherFactors

/-! Ordinary two-descent on the two upper components. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products mem_products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def psK (d : Bool) := if d then [2,7,11,17,233] else [2,5,7,11,17,19,37]
def psJ (d : Bool) := if d then [2,3,7,11,17,19] else [2,3,5,11,37,233]
def psL (d : Bool) := if d then [3,7,17,19,233] else [3,5,7,17,19,37,233]
def classes3 (d : Bool) : ℕ × ℕ × ℕ := if d then (2563,1309,27727) else (1309,2035,22015)
def Classes (d : Bool) (x : ℚ) (k j l : ℕ) :=
  ∃ p q r : ℚ, x=k*p^2 ∧ x-A d=j*q^2 ∧ x-B d=l*r^2

theorem member {n C : ℕ} {ps : List ℕ} (hs : Squarefree n) (dv : n∣C)
    (hp : ∀ p ∈ ps, Nat.Prime p) (h : C ∣ ps.prod^12) : n∈products ps :=
  mem_products hp ((hs.dvd_pow_iff_dvd (by decide : (12:ℕ)≠0)).mp (dv.trans h))

def check (N : ℕ) [NeZero N] (d : Bool) (k j l : ℕ) := possible (autoMasks N d) d k j l
def goalRow (d : Bool) (k j l : ℕ) := (k,j,l)==(1,1,1) || (k,j,l)==classes3 d


end Circle34225Other.Descent
