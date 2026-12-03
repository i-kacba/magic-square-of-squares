import MagicSquareResearch.EdgeJ01SecondDescent

/-! Arithmetic replay of the three masks in the previously certified
2-Selmer calculation, together with the Hilbert-symbol inputs. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent

private def L105 : List (ℚ × ℚ) :=
  [(-1,0),(41,4),(-11/2,-1/2),(2,0),(9/2,-1/2),(-10,-1),(7/2,1/2),(11,0),(17,0)]

private def L385 : List (ℚ × ℚ) :=
  [(-1,0),(95831,4884),(59/2,3/2),(2,0),(569/2,29/2),(-19/2,1/2),(255/2,-13/2),
    (21/2,1/2),(726,37),(17,0)]

private def quadraticProduct (D : ℚ) (mask : ℕ) (g : List (ℚ × ℚ)) : ℚ × ℚ :=
  g.zipIdx.foldl (fun (r,s) ((u,v),j) =>
    if mask.testBit j then (r*u+D*s*v,r*v+s*u) else (r,s)) (1,0)

private def evalMask (mask : ℕ) : ℚ × (ℚ × ℚ) × (ℚ × ℚ) :=
  let q := (([-1,2,3,5,7,11,17] : List ℚ).zipIdx.map
    (fun (v,j) => if mask.testBit j then v else 1)).prod
  (q,quadraticProduct 105 (mask/2^7) L105,quadraticProduct 385 (mask/2^16) L385)

private def equations : List ℕ :=
  [7354369,15738882,3147780,4198408,8396816,16777248,64,3211265,4266624,8832,7823618,28770357,7809452,25856,7802880,7811456,7810048,15728640,24117248,1111940,1048683,58457984,56295424,30408704,45875208,4194390,50073600,50105856,54861840,8269,33664,63242240,36634656,12371,36651008,53411840,64,33554492,33587200,66074624]

private def passes (m : ℕ) : Bool :=
  equations.all (fun r =>
    ((List.range 26).filter (fun j => (r &&& m).testBit j)).length % 2 == 0)

theorem replay_classes :
    passes 668442 = true ∧ passes 11028 = true ∧ passes 661518 = true ∧
    evalMask 668442 = (70,(152075/2,14841/2),(191662,9768)) ∧
    evalMask 11028 = (21,(4683/2,457/2),(1,0)) ∧
    evalMask 661518 = (30,(15/2,1/2),(191662,9768)) := by
  decide +kernel

/-- Inputs for the reflection of the tangent symbol at 2 and 5,
and the nonsquare residue at 7. -/
theorem hilbert_inputs :
    (35 : ℤ) % 8 = 3 ∧ ((-11 : ℤ)-7*35) % 8 = 0 ∧
    (14 : ZMod 5) = 2^2 ∧ ((-11 : ℤ)-2*7) % 5 = 0 ∧
    (∀ t : ZMod 5, t^2 ≠ 2) ∧ (∀ t : ZMod 7, t^2 ≠ -11) ∧
    ((3-1)/2*((7-1)/2)+(7^2-1)/8 : ℕ) % 2 = 1 := by
  decide +kernel

#print axioms replay_classes
#print axioms hilbert_inputs

end MagicSquares.Witness.EdgeSieve.EdgeJ01SecondDescent
