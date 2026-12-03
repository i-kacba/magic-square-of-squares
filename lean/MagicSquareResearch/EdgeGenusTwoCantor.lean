import Mathlib

/-! A finite Cantor-composition certificate modulo 19² for model 03. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeGenusTwo

private abbrev Coefficients := List ℤ

private def coeff (f : Coefficients) (i : ℕ) : ℤ := f[i]?.getD 0

private def equal (f g : Coefficients) : Bool :=
  (List.range (max f.length g.length)).all fun i => (coeff f i)%361 == (coeff g i)%361

private def add (f g : Coefficients) : Coefficients :=
  (List.range (max f.length g.length)).map fun i => coeff f i+coeff g i

private def scale (c : ℤ) (f : Coefficients) : Coefficients := f.map (c * ·)

private def sub (f g : Coefficients) : Coefficients := add f (scale (-1) g)

private def mul (f g : Coefficients) : Coefficients :=
  (List.range (f.length+g.length)).map fun i =>
    ((List.range (i+1)).map fun j => coeff f j * coeff g (i-j)).sum

private def remainderByMonic (f g : Coefficients) : Coefficients := Id.run do
  let mut result := f.toArray
  let degree := g.length-1
  for i in [0:f.length] do
    let largest := f.length-1-i
    if degree ≤ largest then
      let leading := (result[largest]?.getD 0) % 361
      for j in [0:g.length] do
        let k := largest-degree+j
        result := result.set! k (((result[k]?.getD 0)-leading*coeff g j)%361)
  return result.toList

private def degreeBelow (f : Coefficients) (bound : ℕ) : Bool :=
  (List.range f.length).all fun i => if i < bound then true else coeff f i%361 == 0

private structure Mumford where
  u : Coefficients
  v : Coefficients

private def f03 : Coefficients := [0,189,0,4902,0,1309]

private def seed : Mumford := ⟨[-1,1],[80]⟩
private def branch : Mumford := ⟨[0,1],[0]⟩

private def reduce (u V : Coefficients) (out : Mumford) (leading : Option ℤ) : Bool :=
  match leading with
  | none => equal u out.u && equal V out.v &&
      equal (remainderByMonic (sub f03 (mul V V)) out.u) []
  | some c => decide (c % 19 ≠ 0) &&
      equal (sub f03 (mul V V)) (scale c (mul u out.u)) &&
      equal (remainderByMonic (add V out.v) out.u) []

private def tangent (inD out : Mumford) (inverse V : Coefficients)
    (leading : Option ℤ) : Bool :=
  degreeBelow V (2*(inD.u.length-1)) &&
  equal (remainderByMonic (mul inverse (scale 2 inD.v)) inD.u) [1] &&
  equal (remainderByMonic (sub V inD.v) inD.u) [] &&
  reduce (mul inD.u inD.u) V out leading

private def secant (inD inE out : Mumford) (a b V : Coefficients)
    (leading : ℤ) : Bool :=
  degreeBelow V (inD.u.length+inE.u.length-2) &&
  equal (add (mul a inD.u) (mul b inE.u)) [1] &&
  equal (remainderByMonic (sub V inD.v) inD.u) [] &&
  equal (remainderByMonic (sub V inE.v) inE.u) [] &&
  reduce (mul inD.u inE.u) V out (some leading)

private def d2 : Mumford := ⟨[1,359,1],[307,134]⟩
private def d4 : Mumford := ⟨[334,290,1],[260,270]⟩
private def d8 : Mumford := ⟨[301,206,1],[179,288]⟩
private def d16 : Mumford := ⟨[311,266,1],[156,256]⟩
private def d32 : Mumford := ⟨[0,320,1],[190,174]⟩
private def d34 : Mumford := ⟨[35,56,1],[274,16]⟩
private def d8WithBranch : Mumford := ⟨[136,300,1],[141,197]⟩
private def d42WithBranch : Mumford := ⟨[0,132,1],[152,327]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
/-- Five doublings and three coprime compositions from the collision
point and the branch point at zero, with the final Mumford pair. -/
theorem cantor_trace :
    tangent seed d2 [88] [307,134] none = true ∧
    tangent d2 d4 [91,358] [156,107,146,32] (some 59) = true ∧
    tangent d4 d8 [330,61] [172,206,235,231] (some 67) = true ∧
    tangent d8 d16 [270,63] [176,288,175,227] (some 94) = true ∧
    tangent d16 d32 [329,167] [171,90,298,188] (some 34) = true ∧
    secant d32 d2 d34 [99,271] [1,90] [190,298,23,291] 154 = true ∧
    secant d8 branch d8WithBranch [6] [208,355] [0,337,9] 226 = true ∧
    secant d34 d8WithBranch d42WithBranch [259,355] [82,6] [209,158,72,203] 306 = true := by
  decide +kernel

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The arithmetic of the two first-order integrals in the translated
chart, using the two roots of the final u polynomial. -/
theorem logarithm_residue_arithmetic :
    (229 : ZMod 361)^2+132*229=0 ∧
    (327 : ZMod 361)*229+152=308 ∧
    229=1+19*12 ∧ 152=19*8 ∧
    (12 : ZMod 19)/(160 : ZMod 19)+(8 : ZMod 19)/(189 : ZMod 19)=(3 : ZMod 19) ∧
    (12 : ZMod 19)/(160 : ZMod 19)=(11 : ZMod 19) ∧
    (11 : ZMod 19)*3-3*11=0 ∧ (11 : ZMod 19)-3≠0 := by
  decide +kernel

#print axioms cantor_trace
#print axioms logarithm_residue_arithmetic

end MagicSquares.Witness.EdgeSieve.EdgeGenusTwo
