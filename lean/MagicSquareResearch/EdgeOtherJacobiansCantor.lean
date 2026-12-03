import Mathlib

/-! A finite Cantor-composition certificate modulo 43² for model 01. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

private abbrev Coefficients := List ℤ

private def coeff (f : Coefficients) (i : ℕ) : ℤ := f[i]?.getD 0

private def equal (f g : Coefficients) : Bool :=
  (List.range (max f.length g.length)).all fun i => (coeff f i)%1849 == (coeff g i)%1849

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
      let leading := (result[largest]?.getD 0) % 1849
      for j in [0:g.length] do
        let k := largest-degree+j
        result := result.set! k (((result[k]?.getD 0)-leading*coeff g j)%1849)
  return result.toList

private def degreeBelow (f : Coefficients) (bound : ℕ) : Bool :=
  (List.range f.length).all fun i => if i < bound then true else coeff f i%1849 == 0

private structure Mumford where
  u : Coefficients
  v : Coefficients

private def f01 : Coefficients := [0,5040,0,-9651,0,4620]

private def seed : Mumford := ⟨[-1,1],[3]⟩
private def branch : Mumford := ⟨[0,1],[0]⟩

private def reduce (u V : Coefficients) (out : Mumford) (leading : Option ℤ) : Bool :=
  match leading with
  | none => equal u out.u && equal V out.v &&
      equal (remainderByMonic (sub f01 (mul V V)) out.u) []
  | some c => decide (c % 43 ≠ 0) &&
      equal (sub f01 (mul V V)) (scale c (mul u out.u)) &&
      equal (remainderByMonic (add V out.v) out.u) []

private def tangent (inD out : Mumford) (inverse V : Coefficients)
    (leading : Option ℤ) : Bool :=
  degreeBelow V (2*(inD.u.length-1)) &&
  equal (remainderByMonic (mul inverse (scale 2 inD.v)) inD.u) [1] &&
  equal (remainderByMonic (sub V inD.v) inD.u) [] &&
  reduce (mul inD.u inD.u) V out leading

private def secant (inD inE out : Mumford) (a b V : Coefficients)
    (leading : Option ℤ) : Bool :=
  degreeBelow V (inD.u.length+inE.u.length-2) &&
  equal (add (mul a inD.u) (mul b inE.u)) [1] &&
  equal (remainderByMonic (sub V inD.v) inD.u) [] &&
  equal (remainderByMonic (sub V inE.v) inE.u) [] &&
  reduce (mul inD.u inE.u) V out leading

private def d1Branch : Mumford := ⟨[0,1848,1],[0,3]⟩
private def d2 : Mumford := ⟨[1,1847,1],[1063,789]⟩
private def d2Branch : Mumford := ⟨[1682,94,1],[17,707]⟩
private def d3 : Mumford := ⟨[1489,829,1],[201,573]⟩
private def d4 : Mumford := ⟨[787,1804,1],[329,129]⟩
private def d7 : Mumford := ⟨[1451,56,1],[655,106]⟩
private def d4Branch : Mumford := ⟨[566,1821,1],[534,658]⟩
private def d8 : Mumford := ⟨[1715,287,1],[409,825]⟩
private def d15 : Mumford := ⟨[1281,1770,1],[1782,985]⟩
private def d30 : Mumford := ⟨[490,1600,1],[1229,669]⟩
private def d7Branch : Mumford := ⟨[1055,1057,1],[533,589]⟩
private def d15Branch : Mumford := ⟨[1514,702,1],[492,1003]⟩
private def d30Branch : Mumford := ⟨[577,1597,1],[315,1063]⟩
private def d60Branch : Mumford := ⟨[1318,1454,1],[1757,78]⟩
private def d120 : Mumford := ⟨[1584,1751,1],[1610,1413]⟩
private def d60 : Mumford := ⟨[1132,1210,1],[1336,699]⟩
private def d16 : Mumford := ⟨[1385,1806,1],[283,1081]⟩
private def d31 : Mumford := ⟨[548,1478,1],[991,1356]⟩
private def d61 : Mumford := ⟨[679,1169,1],[1770,76]⟩
private def d121 : Mumford := ⟨[82,1688,1],[1244,1218]⟩
private def d241 : Mumford := ⟨[71,0,1],[1419,1290]⟩
private def d8Branch : Mumford := ⟨[429,632,1],[1406,435]⟩
private def d16Branch : Mumford := ⟨[1152,36,1],[1659,1657]⟩
private def d31Branch : Mumford := ⟨[1184,431,1],[1044,588]⟩
private def d61Branch : Mumford := ⟨[912,1598,1],[953,573]⟩
private def d121Branch : Mumford := ⟨[246,631,1],[1815,1198]⟩
private def d242Branch : Mumford := ⟨[824,1699,1],[936,1389]⟩
private def d483Branch : Mumford := ⟨[0,85,1],[1118,1551]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
/-- Compositions modulo 43² for 483 times the collision divisor plus the
branch divisor. Each used inverse or Bézout identity is checked. -/
theorem cantor_trace43 :
    secant branch seed d1Branch [1] [1848] [0,3] none = true ∧
    tangent seed d2 [1541] [1063,789] none = true ∧
    secant branch d2 d2Branch [2,1848] [1] [0,1066,786] (some 922) = true ∧
    secant d1Branch d2Branch d3 [1654,1362] [155,487] [0,951,747,154] (some 321) = true ∧
    tangent d2 d4 [44,1497] [534,1343,479,1345] (some 1146) = true ∧
    secant d3 d4 d7 [1749,191] [1425,1658] [850,746,1190,591] (some 180) = true ∧
    secant d2 d2Branch d4Branch [1243,993] [1635,856] [136,207,247,1262] (some 1194) = true ∧
    tangent d4Branch d8 [1776,395] [829,325,1507,1411] (some 452) = true ∧
    secant d7 d8 d15 [1507,1371] [864,478] [144,1678,1165,1100] (some 1095) = true ∧
    tangent d15 d30 [1357,454] [191,468,1415,325] (some 1617) = true ∧
    secant d3 d4Branch d7Branch [1844,443] [1248,1406] [660,940,1776,1433] (some 750) = true ∧
    secant d7Branch d8 d15Branch [136,429] [505,1420] [1288,1664,301,1095] (some 976) = true ∧
    secant d15 d15Branch d30Branch [465,1113] [1607,736] [340,739,194,1503] (some 469) = true ∧
    secant d30 d30Branch d60Branch [1608,1734] [586,115] [1301,1759,569,366] (some 1021) = true ∧
    tangent d60Branch d120 [917,1512] [421,1441,388,1019] (some 777) = true ∧
    tangent d30 d60 [79,93] [69,962,1125,675] (some 1078) = true ∧
    tangent d8 d16 [1011,1788] [776,655,1637,255] (some 1539) = true ∧
    secant d15 d16 d31 [1292,39] [112,1810] [971,744,43,985] (some 500) = true ∧
    secant d30 d31 d61 [1636,1733] [1422,116] [940,1042,479,1240] (some 768) = true ∧
    secant d60 d61 d121 [1071,647] [137,1202] [1410,1704,1744,686] (some 899) = true ∧
    secant d120 d121 d241 [1794,13] [1085,1836] [1383,738,1602,914] (some 352) = true ∧
    secant d4 d4Branch d8Branch [815,562] [1343,1287] [1684,1504,1545,1036] (some 973) = true ∧
    secant d8 d8Branch d16Branch [1610,353] [1839,1496] [1375,1357,1733,438] (some 452) = true ∧
    secant d15 d16Branch d31Branch [504,788] [1364,1061] [880,835,1123,1288] (some 1458) = true ∧
    secant d30 d31Branch d61Branch [912,1117] [558,732] [120,733,6,708] (some 1664) = true ∧
    secant d60 d61Branch d121Branch [1737,1123] [1321,726] [1516,36,460,1471] (some 1338) = true ∧
    secant d121 d121Branch d242Branch [1109,873] [630,976] [1428,1329,1579,179] (some 1241) = true ∧
    secant d241 d242Branch d483Branch [169,221] [1812,1628] [731,952,1032,464] (some 1037) = true := by
  decide +kernel

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem logarithm_residue43 :
    (1764 : ZMod 1849)^2+85*1764=0 ∧
    (1551 : ZMod 1849)*1764+1118=562 ∧
    1764=(1 : ℕ)+43*41 ∧ (1118 : ℕ)=43*26 ∧
    (41 : ZMod 43)/6+(26 : ZMod 43)/5040=(36 : ZMod 43) ∧
    (41 : ZMod 43)/6=(14 : ZMod 43) ∧
    (14 : ZMod 43)*36-36*14=0 ∧ (14 : ZMod 43)-36≠0 := by
  decide +kernel

#print axioms cantor_trace43
#print axioms logarithm_residue43

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
