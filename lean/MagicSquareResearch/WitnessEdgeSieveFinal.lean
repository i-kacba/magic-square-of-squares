import MagicSquareResearch.WitnessEdgeSieveData64
import MagicSquareResearch.WitnessEdgeSieveData9
import MagicSquareResearch.WitnessEdgeSieveData5
import MagicSquareResearch.WitnessEdgeSieveData169
import MagicSquareResearch.WitnessEdgeSieveData1369
import MagicSquareResearch.WitnessEdgeSieveData23

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

def values (d : Tuple) : List ℕ := [d 0, d 1, d 2, d 3]

def survivors : List (List ℕ) :=
  [[2,13,37,962], [15,42,2,35], [935,238,22,35], [539682,1887,143,2]]

private noncomputable def sixModuli : List LocalTable := [table64,table9,table5,table169,table1369,table23]

private noncomputable def retained : List (List ℕ) :=
  ((tuples primes).filter (fun d => sixModuli.all (fun s => keeps s d))).map values

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem finite_sieve_certificate : (tuples primes).length=6912 ∧ retained.length=4 ∧
    retained.all (fun d => decide (d ∈ survivors)) = true := by decide +kernel

theorem four_classes_cover_every_lift {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SixSquares v) :
    ∃ (d k : Tuple) (m y : ℤ) (n : ℕ), values d ∈ survivors ∧ m.natAbs.Coprime n ∧
      (∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2) ∧ Residual m (n : ℤ) y := by
  have hzero : v ≠ 0 := by
    intro e
    subst v
    exact seed_and_orbit_certificate.2.2.2.2.1 (hs 2)
  obtain ⟨d,k,m,y,n,hinit,hn,hf,hr⟩ := integral_sieve_model hl hu hzero hs
  have hpasses : sixModuli.all (fun s => keeps s d) = true := by
    simp [sixModuli, necessary64 hn hf hr, necessary9 hn hf hr, necessary5 hn hf hr,
      necessary169 hn hf hr, necessary1369 hn hf hr, necessary23 hn hf hr]
  have hm : values d ∈ retained := List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hinit,hpasses⟩,rfl⟩
  have h := List.all_eq_true.mp finite_sieve_certificate.2.2 (values d) hm
  exact ⟨d,k,m,y,n,of_decide_eq_true h,hn,hf,hr⟩

theorem two_controls :
    (∀ i : Fin 4, factors (189 : ℤ) 1 i = (![15,42,2,35] : Fin 4 → ℤ) i *
      ((![18,8,12,2] : Fin 4 → ℤ) i)^2) ∧
    (∀ i : Fin 4, factors (1309 : ℤ) 1 i = (![935,238,22,35] : Fin 4 → ℤ) i *
      ((![2,4,8,6] : Fin 4 → ℤ) i)^2) ∧
    Residual (189 : ℤ) 1 15120 ∧ Residual (1309 : ℤ) 1 104720 ∧
    quartic 189 = (2*15120*24:ℚ)^2 ∧ quartic 1309 = (2*104720*24:ℚ)^2 := by
  unfold Residual
  decide +kernel

#print axioms finite_sieve_certificate
#print axioms four_classes_cover_every_lift
#print axioms two_controls

end MagicSquares.Witness.EdgeSieve
