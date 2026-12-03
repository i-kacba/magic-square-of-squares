import MagicSquareResearch.EdgeOtherJacobiansQuadratic

/-! Local Richelot images and global squareclass intersections for the five
quotients other than 03. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

open EdgeGenusTwo

private def strip (p : ℕ) (n : ℤ) : ℕ → ℕ × ℤ
  | 0 => (0,n)
  | fuel+1 =>
      if n % (p : ℤ) = 0 then
        let tail := strip p (n / (p : ℤ)) fuel
        (tail.1 + 1, tail.2)
      else (0,n)

def decompose (p : ℕ) (n : ℤ) : ℕ × ℤ := strip p n 32

private def normalized (p : ℕ) (n : ℤ) : Bool :=
  let (e,u) := decompose p n
  n == (p : ℤ)^e*u && u % (p : ℤ) != 0

/-- At odd primes the bits record valuation parity and the nonsquare unit bit.
At 2 they record valuation parity and the exponents of -1 and 5 in the odd unit. -/
def feature (p : ℕ) (n : ℤ) : ℕ :=
  let (e,u) := decompose p n
  if p == 2 then
    let r := (u % 8).toNat
    e % 2 + (if r % 4 == 3 then 2 else 0) + (if r == 3 || r == 5 then 4 else 0)
  else
    let r := (u % (p : ℤ)).toNat
    e % 2 + (if r^((p-1)/2) % p == 1 then 0 else 2)

private def width (p : ℕ) : ℕ := if p == 2 then 8 else 4

private def pairCode (p : ℕ) (n m : ℤ) : ℕ := feature p n + width p * feature p m


private def primes : List ℕ := [2,3,5,7,11,17]
private def indices : List (Fin 6) := [0,1,3,4,5]

private def constants (i : Fin 6) (dual : Bool) : ℤ × ℤ :=
  let m := models i
  let k := if dual then -4 else 1
  (k*coefficientA m,k*coefficientB m)

private def abscissae (i : Fin 6) (dual : Bool) (p : ℕ) : List ℤ :=
  match i, dual, p with
  | 0, false, 2 => [-3,-18]
  | 0, true, 2 => [-48,32]
  | 0, false, 3 => [3]
  | 0, false, 11 => [-11]
  | 1, false, 2 => [-2]
  | 1, true, 2 => [32]
  | 1, false, 3 => [6,-12]
  | 1, false, 7 => [2]
  | 1, true, 7 => [1]
  | 1, false, 11 => [1]
  | 1, true, 11 => [-2]
  | 3, false, 2 => [-7]
  | 3, false, 3 => [-9]
  | 3, false, 5 => [1,6]
  | 3, true, 5 => [1,6]
  | 3, false, 11 => [-1]
  | 3, false, 17 => [51]
  | 3, true, 17 => [102]
  | 4, false, 2 => [-48,-288]
  | 4, true, 2 => [-12,-56]
  | 4, false, 7 => [2]
  | 4, true, 7 => [1]
  | 4, false, 11 => [4]
  | 4, true, 11 => [1]
  | 4, false, 17 => [51]
  | 4, true, 17 => [102]
  | 5, false, 2 => [-32]
  | 5, true, 2 => [-12]
  | 5, false, 3 => [3]
  | 5, false, 11 => [-11]
  | 5, false, 17 => [4,28]
  | 5, true, 17 => [2,3]
  | _, _, _ => []

private def hasLocalOrdinate (p : ℕ) (a b x : ℤ) : Bool :=
  let f := x^2+a
  let g := x^2+b
  normalized p x && normalized p f && normalized p g &&
    ((feature p x ^^^ feature p f) ^^^ feature p g) == 0

private def span (generators : List ℕ) : List ℕ :=
  generators.foldl
    (fun words v => (words ++ words.map (fun w => w ^^^ v)).eraseDups) [0]

private def extraCodes (i : Fin 6) (dual : Bool) (p : ℕ) : List ℕ :=
  if i == 3 && dual && p == 2 then [pairCode 2 (-105527772) 11583246827367936] else []

private def localSpan (i : Fin 6) (dual : Bool) (p : ℕ) : List ℕ :=
  let (a,b) := constants i dual
  span (pairCode p a a :: pairCode p b 1 ::
    ((abscissae i dual p).map (fun x => pairCode p x (x^2+a)) ++ extraCodes i dual p))

private def certificate (i : Fin 6) (dual : Bool) (p : ℕ) : Bool :=
  let (a,b) := constants i dual
  normalized p a && normalized p b && (abscissae i dual p).all (hasLocalOrdinate p a b)

theorem dyadic_quadratic_evaluations :
    let a : ℤ := (constants 3 true).1
    let r : ℤ := 2142^2*(-23)
    let s : ℤ := 2142*(-20)
    r = -105527772 ∧ (a-r)^2+a*s^2 = 11583246827367936 ∧
      normalized 2 r = true ∧ normalized 2 ((a-r)^2+a*s^2) = true ∧
      pairCode 2 r ((a-r)^2+a*s^2) = 24 := by
  decide +kernel

theorem finite_support :
    primes.all (fun p => decide p.Prime) = true ∧
    indices.all (fun i =>
      let (a,b) := constants i false
      decide ((2*a.natAbs*b.natAbs*(b-a).natAbs) ∣ (39270 : ℕ)^24)) = true := by
  decide +kernel

def localSizes (i : Fin 6) (dual : Bool) : List ℕ :=
  primes.map (fun p => (localSpan i dual p).length)

theorem all_local_spans :
    indices.all (fun i => primes.all (fun p => certificate i false p && certificate i true p)) = true ∧
    indices.map (fun i => localSizes i false) =
      [[16,8,4,4,4,4],[8,16,4,8,2,4],[8,8,4,4,4,4],[8,4,4,8,8,4],[8,4,4,4,4,4]] ∧
    indices.map (fun i => localSizes i true) =
      [[4,2,4,4,4,4],[8,1,4,2,8,4],[8,2,4,4,4,4],[8,4,4,2,2,4],[8,4,4,4,4,4]] := by
  decide +kernel

private def sUnit (m : ℕ) : ℤ :=
  let basis : List ℤ := [-1,2,3,5,7,11,17]
  (basis.zipIdx.map (fun (q,j) => if m.testBit j then q else 1)).prod

/-- All signed squarefree representatives supported at the six primes. -/
private def classTable : List (ℕ × List ℕ) :=
  (List.range 128).map (fun m => (m, primes.map (fun p => feature p (sUnit m))))

theorem sUnit_normalizations :
    (List.range 128).all (fun m => primes.all (fun p => normalized p (sUnit m))) = true := by
  decide +kernel


private def realSigns (i : Fin 6) (dual : Bool) : List ℕ :=
  let (a,b) := constants i dual
  if a < 0 then (if b < 0 then [0,1,2,3] else [0,3])
  else (if b < 0 then [0,1] else [0])

private def candidateCodes (i : Fin 6) (dual : Bool) : List (ℕ × ℕ) :=
  let rows := primes.map (fun p => (width p, localSpan i dual p))
  let codes := realSigns i dual
  let first := classTable.filter (fun (_,cs) =>
    (rows.zip cs).all (fun ((w,im),c) => im.any (fun n => n % w == c)))
  let second := classTable.filter (fun (_,ds) =>
    (rows.zip ds).all (fun ((w,im),d) => im.any (fun n => n / w == d)))
  first.flatMap (fun (m,cs) =>
    second.filterMap (fun (n,ds) =>
      if codes.contains ((if m.testBit 0 then 1 else 0)+(if n.testBit 0 then 2 else 0)) &&
          (rows.zip (cs.zip ds)).all (fun ((w,im),(c,d)) => im.contains (c+w*d)) then
        some (m,n)
      else none))

def globalSizes (i : Fin 6) : ℕ × ℕ :=
  ((candidateCodes i false).length,(candidateCodes i true).length)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 15000 in
theorem global_class_counts :
    indices.map globalSizes = [(32,4),(16,4),(32,8),(16,4),(16,8)] := by
  decide +kernel

private def affineRows (i : Fin 6) (dual : Bool) : List (ℚ × ℚ × ℚ × ℚ) :=
  match i,dual with
  | 0, false =>
    [(4620,((64033200 : ℚ)/1^3),1155,-5)]
  | 1, false =>
    [(-1020,((65545200 : ℚ)/1^3),-255,105),(2550,((1310904000 : ℚ)/2^3),102,70)]
  | 3, false =>
    [(-1071,((68822460 : ℚ)/1^3),-119,105)]
  | 4, false =>
    [(1360,((142419200 : ℚ)/1^3),85,385),(544,((3625216000 : ℚ)/5^3),34,1)]
  | 5, false =>
    [(6160,((645075200 : ℚ)/1^3),385,85),(8800,((1535278976000 : ℚ)/7^3),22,85)]
  | 5, true =>
    [(660,((538395243724800 : ℚ)/56^3),165,85)]
  | _, _ => []

private def rationalQuadratic (i : Fin 6) (dual : Bool) : List (ℚ × ℚ) :=
  if i == 3 && dual then [(21,30)] else []

private def lowerRows (i : Fin 6) (dual : Bool) : List (ℚ × ℚ) :=
  match i,dual with
  | 0, false => [(-105,-105),(-385,1)]
  | 0, true => [(105,105),(385,1)]
  | 1, false => [(5,5),(-85,1)]
  | 1, true => [(-5,-5),(85,1)]
  | 3, false => [(-21,-21),(-1309,1)]
  | 3, true => [(21,21),(1309,1)]
  | 4, false => [(-15,-15),(255,1)]
  | 4, true => [(15,15),(-255,1)]
  | 5, false => [(-35,-35),(-1155,1)]
  | 5, true => [(35,35),(1155,1)]
  | _, _ => []

private def rationalRows (i : Fin 6) (dual : Bool) : List (ℚ × ℚ) :=
  lowerRows i dual ++ (affineRows i dual).map (fun (_,_,c,d) => (c,d)) ++ rationalQuadratic i dual

private def rationalCertificate (i : Fin 6) (dual : Bool) : Bool :=
  let (a,b) := constants i dual
  let tors := lowerRows i dual
  let aa := tors[0]?.getD (1,1)
  let bb := tors[1]?.getD (1,1)
  decide (IsSquare ((a : ℚ)/aa.1) ∧ IsSquare ((a : ℚ)/aa.2) ∧ IsSquare ((b : ℚ)/bb.1) ∧ bb.2 = 1) &&
    (affineRows i dual).all (fun (z,w,c,d) =>
      decide (w ≠ 0 ∧ w^2 = monic (a : ℚ) (b : ℚ) z ∧ IsSquare (z/c) ∧
        IsSquare ((z^2+a)/d)))

private def independent (l : List (ℚ × ℚ)) : Bool :=
  ((List.range (2^l.length)).drop 1).all (fun m =>
    let ts := (l.zipIdx.filter (fun (_,j) => m.testBit j)).map Prod.fst
    decide (¬ (IsSquare ((ts.map Prod.fst).prod) ∧ IsSquare ((ts.map Prod.snd).prod))))

theorem rational_quadratic_evaluations :
    let a : ℚ := (constants 3 true).1
    let r : ℚ := 2142^2*7/3
    let s : ℚ := 2142*(-48)/3
    r = 10705716 ∧ (a-r)^2+a*s^2 = 366606783406080 ∧
      IsSquare (r/21) ∧ IsSquare (((a-r)^2+a*s^2)/30) := by
  decide +kernel

theorem rational_lower_bounds :
    indices.all (fun i => rationalCertificate i false && rationalCertificate i true) = true ∧
    indices.all (fun i => independent (rationalRows i false) && independent (rationalRows i true)) =
      true ∧
    indices.map (fun i => (2^(rationalRows i false).length,2^(rationalRows i true).length)) =
      [(8,4),(16,4),(8,8),(16,4),(16,8)] := by
  decide +kernel

set_option maxHeartbeats 6000000 in
/-- The two remaining basis classes modulo the rational subgroup on 01. -/
theorem residual_classes01 :
    (candidateCodes 0 false).contains (2,14) = true ∧
    (candidateCodes 0 false).contains (9,9) = true ∧
    independent (rationalRows 0 false ++ [(2,30),(-5,-5)]) = true := by
  decide +kernel

#print axioms residual_classes01
#print axioms dyadic_quadratic_evaluations
#print axioms finite_support
#print axioms all_local_spans
#print axioms sUnit_normalizations
#print axioms global_class_counts
#print axioms rational_quadratic_evaluations
#print axioms rational_lower_bounds

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
