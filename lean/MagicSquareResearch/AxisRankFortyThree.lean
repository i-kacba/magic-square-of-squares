import MagicSquareResearch.MixedInertOffsetsReduction

/-! Finite-field calculations for the signed axis relations of magnitudes
1,2,5 and 3,4,5. The reduction homomorphisms and the lattice argument
are given in the manuscript. -/
namespace MagicSquareAxisFortyThree

open MagicSquareCenter.MixedInertOffsets

abbrev F := ZMod 43
private instance (u : F) : Decidable (Admissible u) := by
  unfold Admissible
  infer_instance

def offsets : List F := [0,3,-3,8,-8,9,-9,13,-13,20,-20]
theorem admissible_table : ∀ u : F, Admissible u ↔ u ∈ offsets := by decide

theorem admissible_pair : ∀ a b : F, a ∈ offsets → b ∈ offsets →
    a+b ∈ offsets → a-b ∈ offsets →
    a=0 ∨ b=0 ∨ ((a=20 ∨ a= -20) ∧ (b=20 ∨ b= -20)) := by decide

abbrev Triple := ℕ × ℕ × ℕ

/-- All six orderings of three given coefficient magnitudes. -/
def orders (a b c : ℕ) : List Triple :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

/-- A signed zero sum in odd characteristic is equivalent to this polynomial identity. -/
def signTest (p : ℕ) (u v : ℕ) (c : Triple) : Bool :=
  let A : ZMod p := (u*c.1 : ℕ)
  let B : ZMod p := c.2.1
  let C : ZMod p := (v*c.2.2 : ℕ)
  decide ((A^2 + B^2 - C^2)^2 = 4*A^2*B^2)

theorem cusp_nineteen :
    (orders 1 2 5).filter (signTest 19 3 9) = [(2,1,5)] ∧
    (orders 1 2 5).filter (signTest 19 5 2) = [(2,1,5)] ∧
    (orders 3 4 5).filter (signTest 19 3 9) = [(5,4,3)] ∧
    (orders 3 4 5).filter (signTest 19 5 2) = [(4,5,3)] := by decide

/-- Normalized step, then the two endpoint cusp parameters up to sign. -/
def cuspRows : List Triple := [(3,8,21),(8,7,14),(9,4,20),(13,5,13),(20,3,16)]

theorem cusp_parameters : cuspRows.all (fun r =>
    let s : F := r.1
    let u : F := r.2.1
    let v : F := r.2.2
    decide ((1-s)*u^2=1 ∧ (1+s)*v^2=1)) = true := by decide

def middleFourOrFive : List Triple := [(5,4,3),(3,4,5),(4,5,3),(3,5,4)]

theorem cusp_fortythree : cuspRows.all (fun r =>
    (middleFourOrFive.filter (signTest 43 r.2.1 r.2.2)).isEmpty) = true := by decide

theorem good_fortythree :
    middleFourOrFive.filter (signTest 11 5 2) = [] := by decide

#print axioms admissible_table
#print axioms admissible_pair
#print axioms cusp_nineteen
#print axioms cusp_parameters
#print axioms cusp_fortythree
#print axioms good_fortythree
end MagicSquareAxisFortyThree
