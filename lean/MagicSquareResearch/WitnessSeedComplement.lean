import MagicSquareResearch.WitnessPrimePowerGrid
import Mathlib.Data.Nat.Sqrt

/-! A finite inverse certificate on exact words from a Bremner complement join. -/

namespace ThreePrimeResidual.FullPrime.SeedComplement

open MagicSquareCenter MagicSquares.Witness

private def m : ℕ := 6458261970458505061265
private def bs : List NormBlock :=
  [(⟨1,2⟩,2),(⟨1,4⟩,2),(⟨7,8⟩,2),(⟨409,1004⟩,2),(⟨491590,574837⟩,2)]

private def w : Fin 9 → G :=
  ![⟨41709147679070572500650766075305621403400225,0⟩,
    ⟨23235891959620630355033817778976488048261025,34637354473968641523031778055617125040886000⟩,
    ⟨23595733414557258576452647358062803608180225,34393231379788439118784603241289937753893000⟩,
    ⟨-40239250548866033568448334817267597311338975,10975231905527224027111486726683913220724000⟩,
    ⟨976739365072018610133433415716822585861025,41697709533345315809067020029368332018946000⟩,
    ⟨23235891959620630355033817778976488048261025,-34637354473968641523031778055617125040886000⟩,
    ⟨23595733414557258576452647358062803608180225,-34393231379788439118784603241289937753893000⟩,
    ⟨-40239250548866033568448334817267597311338975,-10975231905527224027111486726683913220724000⟩,
    ⟨976739365072018610133433415716822585861025,-41697709533345315809067020029368332018946000⟩]

private def sixGrid : Fin 3 → Fin 3 → ℤ :=
  grid ((m:ℤ)^2) 434829644802087751641225758087864662929000
    34781766334875055879711508751837031839844344

private def sevenGrid : Fin 3 → Fin 3 → ℤ := grid (425^2) 41496 138600

private def squareCount (g : Fin 3 → Fin 3 → ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
    (fun p => IsSquare (g p.1 p.2 : ℚ))).card

set_option maxHeartbeats 0 in
theorem exact_seed_join :
    Lines sevenGrid (3*425^2) ∧ Function.Injective2 sevenGrid ∧
    (∀ i j, 0<sevenGrid i j) ∧ squareCount sevenGrid=7 ∧
    Lines sixGrid (3*(m:ℤ)^2) ∧ Function.Injective2 sixGrid ∧
    (∀ i j, 0<sixGrid i j) ∧ squareCount sixGrid=6 ∧
    (425:ℕ)/5^2=17 ∧ 17 ∣ m ∧ Nat.Coprime (m/17) 17 ∧
    Nat.lcm (425/5^2) (m/17)=m ∧ blockNorm bs=m^2 := by
  unfold sixGrid sevenGrid Lines Function.Injective2 squareCount
  decide +kernel

set_option maxHeartbeats 0 in
private theorem emitted_words (i : Fin 9) :
    (gaussianProducts bs).any (fun z => decide (w i=z^2)) = true := by
  fin_cases i <;> decide +kernel

theorem control_words (i : Fin 9) : SquaredWord bs (w i) := by
  obtain ⟨z,hz,h⟩ := List.any_eq_true.mp (emitted_words i)
  exact ⟨z,hz,of_decide_eq_true h⟩

private def err (i j k : Fin 9) (twice s t : Bool) : G :=
  (if twice then w i+w i else w i) + signed s (w j) + signed t (w k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem kernel_scan (i : Fin 9) :
    ∀ (j k : Fin 9) (twice s t : Bool), i≠j → i≠k → j≠k →
      let S := err i j k twice s t
      let N := primitiveNorm S
      let Q := N.sqrt.sqrt
      S≠0 ∧ (Q^4≠N ∨ Q≤1 ∨ ¬Q.Coprime m) := by
  fin_cases i <;> decide +kernel

theorem no_control_fourth_root {i j k : Fin 9} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (twice s t : Bool) {Q : ℕ} (big : 1<Q) (cop : Q.Coprime m) :
    primitiveNorm (err i j k twice s t) ≠ Q^4 := by
  intro equal
  have ⟨_,test⟩ := kernel_scan i j k twice s t hij hik hjk
  have square : Q^4=(Q^2)^2 := by ring
  rw [equal,square,Nat.sqrt_eq',Nat.sqrt_eq'] at test
  rcases test with h|h|h
  · exact h square
  · exact (not_le_of_gt big) h
  · exact h cop

#print axioms exact_seed_join
#print axioms control_words
#print axioms no_control_fourth_root

end ThreePrimeResidual.FullPrime.SeedComplement
