import MagicSquareResearch.EdgeOtherJacobiansLocal

/-! Full 2-descent arithmetic on the 01 quotient. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians.FullTwo

open EdgeOtherJacobians

private abbrev Quadratic := ℚ × ℚ
private abbrev ProductAlgebra := ℚ × Quadratic × Quadratic

private def a : ℤ := -22411620
private def b : ℤ := -22176000
private def primes : List ℕ := [2,3,5,7,11,17]
private def places : List ℕ := 0 :: primes

private def units105 : List Quadratic :=
  [(-1,0),(41,4),(-11/2,-1/2),(2,0),(9/2,-1/2),(-10,-1),(7/2,1/2),(11,0),(17,0)]

private def units385 : List Quadratic :=
  [(-1,0),(95831,4884),(59/2,3/2),(2,0),(569/2,29/2),(-19/2,1/2),(255/2,-13/2),
    (21/2,1/2),(726,37),(17,0)]

private def globalBasis : List ProductAlgebra :=
  ([-1,2,3,5,7,11,17] : List ℚ).map (fun q => (q,(1,0),(1,0))) ++
    units105.map (fun q => (1,q,(1,0))) ++ units385.map (fun q => (1,(1,0),q))

private def v (p : ℕ) (x : ℚ) : ℤ :=
  ((decompose p x.num).1 : ℤ) - ((decompose p x.den).1 : ℤ)

private def bit (p : ℕ) (x : ℚ) : ℕ :=
  if p == 0 then (if x < 0 then 1 else 0)
  else feature p x.num ^^^ feature p x.den

private def baseWidth (p : ℕ) : ℕ := if p == 0 then 1 else if p == 2 then 3 else 2

private def sign (D : ℕ) (c d : ℚ) : ℕ :=
  if c*d ≥ 0 then (if c < 0 ∨ d < 0 then 1 else 0)
  else if c^2 < (D : ℚ)*d^2 then (if d < 0 then 1 else 0)
  else if c < 0 then 1 else 0

private def root (D p : ℕ) : ℤ :=
  match D,p with
  | 105,2 => 32599405
  | 385,2 => 93698241
  | 385,3 => 47848118
  | _,_ => 0

private def qNorm (D : ℕ) (u : Quadratic) : ℚ := u.1^2-(D : ℚ)*u.2^2

private def quadCode (p D : ℕ) (u : Quadratic) : ℕ × ℕ :=
  let (c,d) := u
  if p == 0 then (sign D c d+2*sign D c (-d),2)
  else if feature p D == 0 then
    let r : ℚ := root D p
    let w := baseWidth p
    (bit p (c+d*r)+2^w*bit p (c-d*r),2*w)
  else if D % p == 0 then
    -- The quadratic uniformizer is sqrt(D).
    if d == 0 || (c != 0 && v p c ≤ v p d) then
      (bit p (c/(D : ℚ)^(v p c)) &&& 2,2)
    else (1+(bit p (d/(D : ℚ)^(v p d)) &&& 2),2)
  else
    -- In the unramified quadratic field the residue character is that of the norm.
    let e := if c == 0 then v p d else if d == 0 then v p c else min (v p c) (v p d)
    ((e % 2).toNat+(bit p (qNorm D u) &&& 2),2)

private def code (p : ℕ) (u : ProductAlgebra) : ℕ :=
  let (q,s,t) := u
  let (a,w) := quadCode p 105 s
  let (b,_) := quadCode p 385 t
  bit p q + 2^(baseWidth p)*(a+2^w*b)

private def codeWidth (p : ℕ) : ℕ :=
  baseWidth p + (quadCode p 105 (1,0)).2 + (quadCode p 385 (1,0)).2

private def affineInputs (p : ℕ) : List ℤ :=
  match p with
  | 2 => [4620,-3,55440,-18]
  | 3 | 11 => [4620]
  | _ => []

private def torsionA : ProductAlgebra :=
  (a,(0,(-462*(b-a) : ℤ)),((a-b : ℤ),0))

private def torsionB : ProductAlgebra :=
  (b,((b-a : ℤ),0),(0,(-240*(a-b) : ℤ)))

private def localInputs (p : ℕ) : List ProductAlgebra :=
  torsionA :: torsionB ::
    (affineInputs p).map (fun x => ((x : ℚ),((x : ℚ),-462),((x : ℚ),-240)))

private def safeSplit (p D : ℕ) (u : Quadratic) : Bool :=
  if p == 0 || feature p D != 0 || u.2 == 0 then true
  else
    let (a,b) := u
    let (r,k) : ℚ × ℤ := (root D p, if p == 2 then 27 else 18)
    let margin : ℤ := if p == 2 then 3 else 1
    a+b*r != 0 && a-b*r != 0 &&
      v p (a+b*r)+margin ≤ k+v p b && v p (a-b*r)+margin ≤ k+v p b

theorem local_inputs :
    (32599405^2-105 : ℤ) % 2^28 = 0 ∧
    (93698241^2-385 : ℤ) % 2^28 = 0 ∧
    (47848118^2-385 : ℤ) % 3^18 = 0 ∧
    (a = -462^2*105 ∧ b = -240^2*385) ∧
    primes.all (fun p => (affineInputs p).all (fun x =>
      x != 0 && x^2+a != 0 && x^2+b != 0 &&
      ((feature p x ^^^ feature p (x^2+a)) ^^^ feature p (x^2+b)) == 0)) = true ∧
    places.all (fun p => (globalBasis ++ localInputs p).all
      (fun (_,u,w) => safeSplit p 105 u && safeSplit p 385 w)) = true := by
  decide +kernel

/-- Elimination uses the highest bit as pivot, so the resulting list has
one element per nonzero row of an echelon basis. -/
private def pivot (r : ℕ) : ℕ :=
  (List.range 26).foldl (fun top j => if r.testBit j then j else top) 0

private def reduce (rows : List ℕ) (v : ℕ) : ℕ :=
  rows.foldl (fun x r => if x.testBit (pivot r) then x ^^^ r else x) v

private def echelon (rows : List ℕ) : List ℕ :=
  rows.foldl (fun acc r =>
    let w := reduce acc r
    if w == 0 then acc else acc ++ [w]) []

private def transpose (w : ℕ) (cols : List ℕ) : List ℕ :=
  (List.range w).map (fun k =>
    (cols.zipIdx).foldl (fun a (col,i) => if col.testBit k then a+2^i else a) 0)

private def normCode (u : ProductAlgebra) : ℕ :=
  let (q,s,t) := u
  let n := q*qNorm 105 s*qNorm 385 t
  (primes.zipIdx).foldl (fun a (p,j) => a+(bit p n % 2)*2^(j+1)) (bit 0 n)

private def localBasis (p : ℕ) : List ℕ := echelon ((localInputs p).map (code p))

private def equations : List ℕ :=
  transpose 7 (globalBasis.map normCode) ++ places.flatMap (fun p =>
    transpose (codeWidth p) (globalBasis.map (fun g => reduce (localBasis p) (code p g))))

set_option maxHeartbeats 6000000 in
theorem matrix_dimensions :
    globalBasis.length = 26 ∧
    places.map (fun p => (localBasis p).length) = [2,6,3,2,2,2,2] ∧
    (echelon equations).length = 21 := by
  decide +kernel

theorem units_nonsquare_inputs :
    (41 : ℤ)^2-105*4^2 = 1 ∧ (95831 : ℤ)^2-385*4884^2 = 1 ∧
    ¬ IsSquare (20 : ℚ) ∧ ¬ IsSquare (21 : ℚ) ∧
    ¬ IsSquare (47915 : ℚ) ∧ ¬ IsSquare (47916 : ℚ) := by
  decide +kernel

#print axioms local_inputs
#print axioms matrix_dimensions
#print axioms units_nonsquare_inputs

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians.FullTwo
