import MagicSquareResearch.EdgeJ01FisherYanFunction

/-! Exact coefficient arithmetic for the five Fisher–Yan quartic covariants.
An exponent vector (a,b,c,d) has key a+8b+64c+512d. The largest degree
in these computations is six, so key addition has no carries. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula

abbrev Coeffs (R : Type) := List (Nat × R)

def insert [Zero R] [Add R] [DecidableEq R] (k : Nat) (c : R) :
    Coeffs R → Coeffs R
  | [] => if c = 0 then [] else [(k,c)]
  | (j,d) :: rest =>
    if c = 0 then (j,d) :: rest
    else if k < j then (k,c) :: (j,d) :: rest
    else if k = j then
      if c+d = 0 then rest else (k,c+d) :: rest
    else (j,d) :: insert k c rest

def add [Zero R] [Add R] [DecidableEq R] (p q : Coeffs R) : Coeffs R :=
  q.foldl (fun acc (k,c) => insert k c acc) p

def mul [Zero R] [Add R] [Mul R] [DecidableEq R] (p q : Coeffs R) : Coeffs R :=
  p.foldl (fun acc (k,c) => q.foldl (fun acc (j,d) => insert (k+j) (c*d) acc) acc) []

def scale [Zero R] [Mul R] [DecidableEq R] (c : R) (p : Coeffs R) : Coeffs R :=
  if c = 0 then [] else (p.map fun (k,d) => (k,c*d)).filter (fun x => x.2 != 0)

def coeff [Zero R] (p : Coeffs R) (k : Nat) : R :=
  ((p.find? fun x => x.1 == k).map Prod.snd).getD 0

def quadKeys : List Nat := [2,16,128,1024,9,65,513,72,520,576]

private def qsum (l : List (Coeffs ℚ)) : Coeffs ℚ :=
  l.foldl add []

private def lambdaCoeffs (i : Fin 4) (j : Fin 6) : Coeffs ℚ :=
  ((List.finRange 4).map fun k =>
    (8^k.val, lambda (fun l => if l = k then 1 else 0) i j)).filter (fun a => a.2 != 0)

private abbrev Dense := Array (Array ℚ)

private def entry (A : Dense) (i j : Nat) : ℚ := (A[i]!)[j]!

private def matrix (f : Fin 6 → Fin 6 → ℚ) : Dense :=
  (List.finRange 6).toArray.map fun i => (List.finRange 6).toArray.map (f i)

private def denseMul (A B : Dense) : Dense :=
  matrix fun i j => ((List.finRange 6).map fun k =>
    entry A i.val k.val * entry B k.val j.val).sum

private def image (A : Dense) : Array (Array (Coeffs ℚ)) :=
  (List.finRange 4).toArray.map fun i => (List.finRange 4).toArray.map fun j =>
    qsum ((List.finRange 6).flatMap fun k => (List.finRange 6).map fun l =>
      scale (entry A k.val l.val) (mul (lambdaCoeffs i k) (lambdaCoeffs j l)))

private def imageEntry (B : Array (Array (Coeffs ℚ))) (i j : Fin 4) : Coeffs ℚ :=
  (B[i.val]!)[j.val]!

private def minor (B : Fin 4 → Fin 4 → Coeffs ℚ) (i j k l : Fin 4) : Coeffs ℚ :=
  add (mul (B i k) (B j l)) (scale (-1) (mul (B i l) (B j k)))

private def detThree (B : Fin 4 → Fin 4 → Coeffs ℚ) : Coeffs ℚ :=
  qsum [mul (B 0 0) (minor B 1 2 1 2),
    scale (-1) (mul (B 0 1) (minor B 1 2 0 2)),
    mul (B 0 2) (minor B 1 2 0 1)]

private def wedge : Fin 6 → Fin 4 × Fin 4 × ℚ :=
  ![(0,1,1),(0,2,1),(1,2,1),(0,3,1),(1,3,-1),(2,3,1)]

private def star (Q : Dense) (B : Fin 4 → Fin 4 → Coeffs ℚ) : Coeffs ℚ :=
  qsum ((List.finRange 6).flatMap fun r => (List.finRange 6).map fun s =>
    let (i,j,a) := wedge r
    let (k,l,b) := wedge s
    scale (a*b*entry Q r.val s.val) (minor B i j k l))

private def sexticCoeffs : List ℚ := [0,4620,23100,36549,17247,-813,9]

private def qMatrix (T : Dense) (j : Nat) : Dense :=
  ((sexticCoeffs.drop (j+1)).reverse).foldl (fun Q c =>
    let M := denseMul Q T
    matrix fun i k => entry M i.val k.val + (c/9)*G i k) (matrix fun _ _ => 0)

private def powerPencil (h : Mat6) (i : Nat) : Dense :=
  let T := denseMul (matrix G) (matrix h)
  (List.range i).foldl (fun S _ => denseMul S T) (matrix G)

/-- The numerators of E₁ and E₃ before the division by x₄². -/
def eNumerator (h : Mat6) (i : Nat) : Coeffs ℚ :=
  detThree (imageEntry (image (powerPencil h i)))

private def divideX4Sq (p : Coeffs ℚ) : Coeffs ℚ :=
  p.map fun (k,c) => (k-1024,c)

/-- The five forms of §2.6 in the signed exterior-square basis. -/
def covariants (h : Mat6) : List (Coeffs ℚ) :=
  let T := denseMul (matrix G) (matrix h)
  let B := imageEntry (image (matrix h))
  let Q0 := qMatrix T 0
  let Q1 := qMatrix T 1
  let Q2 := qMatrix T 2
  let Q4 := matrix fun i j =>
    23100*entry Q2 i.val j.val - 36549*entry Q1 i.val j.val + 17247*entry Q0 i.val j.val
  let F0 := scale (1/18) (divideX4Sq (eNumerator h 1))
  [F0,
   add (star Q2 B) (scale (-2*17247) F0),
   add (scale (-1) (star Q1 B)) (scale 36549 F0),
   star Q0 B,
   qsum [scale 9 (divideX4Sq (eNumerator h 3)),
     scale (-1) (star Q4 B),
     scale (-(4620*(-813)-4*23100*17247+2*36549^2)) F0]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Both determinant numerators can be divided coefficientwise by x₄². -/
theorem e_numerators_divisible (i : Fin 3) :
    (eNumerator (H i) 1).all (fun (k,_) => 1024 ≤ k) = true ∧
    (eNumerator (H i) 3).all (fun (k,_) => 1024 ≤ k) = true := by
  fin_cases i <;> decide +kernel

#print axioms e_numerators_divisible

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula
