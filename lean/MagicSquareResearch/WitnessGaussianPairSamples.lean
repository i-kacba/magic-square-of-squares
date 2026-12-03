import MagicSquareResearch.WitnessGaussianPair

/-! The maximizing examples from the two finite searches. -/

namespace MagicSquares.Witness.GaussianPair

open MagicSquareCenter

def pairGrid (r s t w : ℤ) : Fin 3 → Fin 3 → ℤ :=
  grid ((r^2+s^2)*(t^2+w^2)) ((r^2-s^2)*(2*t*w)) ((2*r*s)*(t^2-w^2))

def SampleInput (q m n : ℕ) (r s t w : ℤ) (legs : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let a := r^2-s^2
  let b := 2*r*s
  let c := 2*t*w
  let d := t^2-w^2
  let H := q*m^2
  let K := q*n^2
  let z := q*m*n
  Nat.Prime q ∧ q%8=1 ∧ r^2+s^2 = (H:ℤ) ∧ t^2+w^2 = (K:ℤ) ∧
    legs=(a,b,c,d) ∧ a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ d%2=1 ∧
    a.natAbs.Coprime b.natAbs ∧ c.natAbs.Coprime d.natAbs ∧
    a^2+b^2=(H:ℤ)^2 ∧ c^2+d^2=(K:ℤ)^2 ∧ H*K=z^2 ∧ H.gcd K=q ∧
    (z^2).gcd ((a*c).natAbs.gcd (b*d).natAbs)=1

def RootLabel (z : ℤ) : Option ℕ → Prop
  | none => ¬ IsSquare z
  | some r => z=(r:ℤ)^2

instance (z : ℤ) (r : Option ℕ) : Decidable (RootLabel z r) := by
  cases r <;> unfold RootLabel <;> infer_instance

def SixSquareGrid (G V : Fin 3 → Fin 3 → ℤ) (R : Fin 3 → Fin 3 → Option ℕ) (s : ℤ) : Prop :=
  (∀ i j, G i j=V i j ∧ 0<G i j ∧ RootLabel (G i j) (R i j)) ∧
  G.Injective2 ∧ Lines G s ∧
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => IsSquare (G ij.1 ij.2))).card=6

theorem class73_six_square_sample :
    SampleInput 73 5 29 36 23 228 97 (767,1656,44232,42575) ∧
    SixSquareGrid (pairGrid 36 23 228 97)
      ![![145968169,7612081,182546425], ![148620481,112042225,75463969],
        ![41538025,216472369,78116281]]
      ![![none,some 2759,none], ![some 12191,some 10585,some 8687],
        ![some 6445,some 14713,none]] 336126675 := by
  unfold SampleInput SixSquareGrid Function.Injective2 Lines
  decide +kernel

theorem class137_six_square_sample :
    SampleInput 137 1 109 11 4 1241 296 (105,88,734672,1452465) ∧
    SixSquareGrid (pairGrid 11 4 1241 296)
      ![![300135049,18037009,350811409], ![273670849,222994489,172318129],
        ![95177569,427951969,145853929]]
      ![![none,some 4247,none], ![some 16543,some 14933,some 13127],
        ![none,some 20687,some 12077]] 668983467 := by
  unfold SampleInput SixSquareGrid Function.Injective2 Lines
  decide +kernel

#print axioms class73_six_square_sample
#print axioms class137_six_square_sample

end MagicSquares.Witness.GaussianPair
