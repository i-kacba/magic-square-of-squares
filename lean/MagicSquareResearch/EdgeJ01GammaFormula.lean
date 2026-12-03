import MagicSquareResearch.EdgeJ01GammaCovariants

/-! The selected Fisher–Yan numerator as a finite coefficient identity.
The variables name the monomials of a quadratic. The geometry and
Cassels–Tate pairing theorem are used separately. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula

/-- Coordinates in the ordered basis 1, s, t, st with s² = 105, t² = 385. -/
structure Biquad where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

namespace Biquad

def rat (a : ℚ) : Biquad := ⟨a,0,0,0⟩

instance : OfNat Biquad n := ⟨rat n⟩
instance : Zero Biquad := ⟨rat 0⟩
instance : Add Biquad := ⟨fun ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ => ⟨a+x,b+y,c+z,d+w⟩⟩
instance : Neg Biquad := ⟨fun ⟨a,b,c,d⟩ => ⟨-a,-b,-c,-d⟩⟩
instance : Sub Biquad := ⟨fun x y => x + -y⟩
instance : Mul Biquad := ⟨fun ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ =>
  ⟨a*x+105*b*y+385*c*z+40425*d*w,
   a*y+b*x+385*(c*w+d*z),
   a*z+c*x+105*(b*w+d*y),
   a*w+b*z+c*y+d*x⟩⟩

def norm (u : Biquad) : ℚ :=
  let p := u.a*u.a+105*u.b*u.b-385*(u.c*u.c+105*u.d*u.d)
  let q := 2*u.a*u.b-770*u.c*u.d
  p*p-105*q*q

def inv (u : Biquad) : Biquad :=
  let p := u.a*u.a+105*u.b*u.b-385*(u.c*u.c+105*u.d*u.d)
  let q := 2*u.a*u.b-770*u.c*u.d
  ⟨u.a,u.b,-u.c,-u.d⟩ * ⟨p/u.norm,-q/u.norm,0,0⟩

instance : Div Biquad := ⟨fun x y => x * y.inv⟩


end Biquad

open Biquad (rat)

private def s : Biquad := ⟨0,1,0,0⟩
private def t : Biquad := ⟨0,0,1,0⟩
private def roots : Fin 6 → Biquad :=
  ![0,-1,20+2*s,20-2*s,(77+4*t)/3,(77-4*t)/3]

private def quadPairs : List (Fin 4 × Fin 4) :=
  [(0,0),(1,1),(2,2),(3,3),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private def mon (i : Fin 4) : Nat := 8^i.val

private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

private def partitions : List (List (Fin 6)) :=
  (pairs ((List.finRange 6).drop 1)).map fun (i,j) => [0,i,j]

private def complement (J : List (Fin 6)) : List (Fin 6) :=
  (List.finRange 6).filter fun i => !J.contains i

private def prod (xs : List Biquad) : Biquad := xs.foldl (· * ·) 1
private def sum (xs : List Biquad) : Biquad := xs.foldl (· + ·) 0

private def weights (J : List (Fin 6)) : List Biquad :=
  let C := complement J
  let r2 := -sum (J.map roots)
  let s2 := -sum (C.map roots)
  let r1 := sum ((pairs J).map fun (i,j) => roots i * roots j)
  let s1 := sum ((pairs C).map fun (i,j) => roots i * roots j)
  let r0 := -prod (J.map roots)
  let s0 := -prod (C.map roots)
  let L1 := 9*(r0*s2+r2*s0)
  let L2 := 9*(r0+s0)
  let L3 := 9*(r1+s1)
  [L2*L2-L1*L3,L1,L2,L3,1]

private def partitionQuartic (fs : List (Coeffs ℚ)) (J : List (Fin 6)) : Coeffs Biquad :=
  ((fs.zip (weights J)).map fun (f,w) =>
    scale w (f.map fun (k,c) => (k,rat c))).foldl add []

private def basis (i : Fin 3) : Mat6 := ![basis0,basis1,basis2] i

private def changeBasis : Mat6 :=
  !![1,0,0,0,0,0;
     0,1,0,0,0,0;
     0,0,820,8400,0,0;
     0,0,80,820,0,0;
     0,0,0,0,12089/9,237160/9;
     0,0,0,0,616/9,12089/9]

private def sample : Fin 6 → ℚ := ![1,5,11,19,29,41]

private def etale (i : Fin 3) : Fin 6 → Biquad :=
  let v := (changeBasis*basis i).mulVec sample
  ![rat (v 0),rat (v 1),rat (v 2)+rat (v 3)*s,rat (v 2)-rat (v 3)*s,
    rat (v 4)+rat (v 5)*t,rat (v 4)-rat (v 5)*t]

private def classValue (i : Fin 3) : Fin 6 → Biquad :=
  let c : ℚ := (![70,21,30] : Fin 3 → ℚ) i
  let a : ℚ := (![35/2,483/2,15/2] : Fin 3 → ℚ) i
  let b : ℚ := (![1/2,-47/2,1/2] : Fin 3 → ℚ) i
  let d : ℚ := (![22,1,22] : Fin 3 → ℚ) i
  ![1,rat c,rat a+rat b*s,rat a-rat b*s,rat d,rat d]

private def xi (i : Fin 3) (j : Fin 6) : Biquad :=
  classValue i j * etale i j * etale i j

private def orientedM (i : Fin 3) : Biquad :=
  rat (orientedNorm i) * prod ((List.finRange 6).map (etale i))

private def nu (j : Fin 6) : Biquad :=
  let nu0 : Fin 6 → Biquad := ![1,7,(49-5*s)/2,(49+5*s)/2,1,1]
  classValue 2 j * nu0 j * prod ((List.finRange 3).map fun i => etale i j)

private def specializationMatrix (i : Fin 3) : Mat4 :=
  let h := H i
  let a := skew (h.mulVec sample) * skew sample * skew ((h*G*h).mulVec sample)
  a + a.transpose

private def pairedProduct (J : List (Fin 6)) (i : Fin 3) : Biquad :=
  prod (J.map (xi i))

private def w (J : List (Fin 6)) (i : Fin 3) : Biquad :=
  pairedProduct J i + pairedProduct (complement J) i + 2*orientedM i

private def chi (i : Fin 3) (Q : Coeffs Biquad) : Biquad :=
  let A := specializationMatrix i
  sum (quadPairs.map fun (j,k) => coeff Q (mon j+mon k) * rat (A j k))

private def signedRoot (J : List (Fin 6)) : Biquad :=
  prod (J.map nu) *
    prod ((List.finRange 3).map fun i => 1 + orientedM i / pairedProduct J i)

private def evaluate (Q : Coeffs Biquad) (x : Fin 4 → ℚ) : Biquad :=
  sum (quadPairs.map fun (j,k) => coeff Q (mon j+mon k) * rat (x j*x k))

private def symMatrix (Q : Coeffs Biquad) (i j : Fin 4) : Biquad :=
  coeff Q (mon i+mon j) / (if i = j then 1 else 2)

private def detRows : List (List Biquad) → ℕ → Biquad
  | _, 0 => 1
  | [], _+1 => 0
  | r :: rs, n+1 =>
    sum (r.zipIdx.map fun (c,j) =>
      (if j%2 = 0 then c else -c) * detRows (rs.map (·.eraseIdx j)) n)

private def minorAtFirst (Q : Coeffs Biquad) : Biquad :=
  detRows (((List.finRange 4).drop 1).map fun i =>
    ((List.finRange 4).drop 1).map (symMatrix Q i)) 3

private def determinant (Q : Coeffs Biquad) : Biquad :=
  detRows ((List.finRange 4).map fun i => (List.finRange 4).map (symMatrix Q i)) 4

/-- The diagonal dual value at z = e₁ in Lemma 3.12. -/
private def dualAtFirst (Q : Coeffs Biquad) : Biquad :=
  minorAtFirst Q / (4*determinant Q)

private structure Term where
  quartic : Coeffs Biquad
  alpha : Biquad
  quad : Coeffs Biquad
  value : Biquad
  specialization : Biquad

private def term (J : List (Fin 6)) (i : Fin 3) (fs : List (Coeffs ℚ))
    (factor : Biquad × Coeffs Biquad) : Term :=
  let (alpha,Q) := factor
  ⟨partitionQuartic fs J,alpha,Q,w J i,chi i Q⟩

private def validTerm (r : Term) : Bool :=
  decide (r.alpha.norm ≠ 0 ∧ r.specialization.norm ≠ 0 ∧ r.value.norm ≠ 0 ∧
    r.quartic = scale r.alpha (mul r.quad r.quad) ∧
    -9*r.value = r.alpha*r.specialization*r.specialization)

private def signedWeight (mu0 : Biquad) (e h r : Term) : Biquad :=
  mu0*r.specialization/(r.value*e.specialization*h.specialization)

private def checkPartition (J : List (Fin 6)) (e h r : Term) : Bool :=
  let mu0 := signedRoot J
  let mu := signedWeight mu0 e h r
  validTerm e && validTerm h && validTerm r &&
    (List.finRange 3).all (fun i => decide ((pairedProduct J i).norm ≠ 0)) &&
    decide ((determinant r.quad).norm ≠ 0 ∧
      mu0*mu0 = e.value*h.value*r.value ∧
      e.alpha*h.alpha = -9*mu*mu*r.alpha)

/-- The factor data are checked against the three complete partition
quartics before their signed trace summand is accepted. -/
def partitionRow (fs : Fin 3 → List (Coeffs ℚ))
    (factors : Fin 10 → Fin 3 → Biquad × Coeffs Biquad) (j : Fin 10) :
    Bool × Coeffs Biquad :=
  let J := partitions[j.val]?.getD []
  let e := term J 0 (fs 0) (factors j 0)
  let h := term J 1 (fs 1) (factors j 1)
  let r := term J 2 (fs 2) (factors j 2)
  let mu := signedWeight (signedRoot J) e h r
  (checkPartition J e h r, scale (mu*evaluate h.quad anchorX*dualAtFirst r.quad) e.quad)

def traceCoefficients (fs : Fin 3 → List (Coeffs ℚ))
    (factors : Fin 10 → Fin 3 → Biquad × Coeffs Biquad) : Coeffs Biquad :=
  (List.ofFn (fun j => (partitionRow fs factors j).2)).foldl add []

def scaledGammaCoefficients : Coeffs Biquad :=
  (quadKeys.zip gammaCoefficients).foldl (fun acc (k,c) =>
    insert k (rat ((141837884404125/518144 : ℚ)*(c : ℚ))) acc) []

theorem partition_count : partitions.length = 10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The specialized change of square root and its signed norm. -/
theorem oriented_specialization :
    ((List.finRange 3).all fun i => decide
      (prod ((List.finRange 6).map (xi i)) = orientedM i * orientedM i)) = true ∧
    ((List.finRange 6).all fun j => decide
      (xi 0 j*xi 1 j*xi 2 j = nu j*nu j)) = true ∧
    orientedM 0*orientedM 1*orientedM 2 = prod ((List.finRange 6).map nu) := by
  decide +kernel

#print axioms oriented_specialization

#print axioms partition_count

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula
