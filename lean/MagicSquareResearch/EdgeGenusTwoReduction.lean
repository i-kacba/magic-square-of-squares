import MagicSquareResearch.EdgeGenusTwo

/-! Exact finite-field point counts for torsion reduction. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeGenusTwo

def squareMask (p : ℕ) : ℕ :=
  match p with
  | 13 => 5659
  | 19 => 199411
  | 29 => 332473075
  | 37 => 96068509339
  | _ => 0

def squareResidue {p : ℕ} (x : ZMod p) : Bool := (squareMask p).testBit x.val

theorem square_masks :
    (∀ x : ZMod 13, squareResidue x = true ↔ IsSquare x) ∧
    (∀ x : ZMod 19, squareResidue x = true ↔ IsSquare x) ∧
    (∀ x : ZMod 29, squareResidue x = true ↔ IsSquare x) ∧
    (∀ x : ZMod 37, squareResidue x = true ↔ IsSquare x) := by
  unfold IsSquare
  decide +kernel

theorem two_nonsquare :
    squareResidue (2 : ZMod 13) = false ∧ squareResidue (2 : ZMod 19) = false ∧
    squareResidue (2 : ZMod 29) = false ∧ squareResidue (2 : ZMod 37) = false := by
  decide +kernel

def ordinateCount {p : ℕ} (x : ZMod p) : ℕ :=
  if x = 0 then 1 else if squareResidue x then 2 else 0

def quadraticMul {p : ℕ} (a b : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (a.1*b.1 + 2*a.2*b.2, a.1*b.2 + a.2*b.1)

def quadraticNorm {p : ℕ} (a : ZMod p × ZMod p) : ZMod p :=
  a.1^2-2*a.2^2

def quadraticQuintic {p : ℕ} (m : QuotientModel) (x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let xx := quadraticMul x x
  quadraticMul (quadraticMul ((m.twist : ZMod p)*x.1,(m.twist : ZMod p)*x.2)
    ((m.a : ZMod p)*xx.1+m.b,(m.a : ZMod p)*xx.2))
    ((m.c : ZMod p)*xx.1+m.d,(m.c : ZMod p)*xx.2)

def fieldCount (m : QuotientModel) (p : ℕ) : ℕ :=
  1+((List.range p).map (fun x => ordinateCount (quintic m (x : ZMod p)))).sum

def quadraticCount (m : QuotientModel) (p : ℕ) : ℕ :=
  1+((List.range p).map (fun x =>
    ((List.range p).map (fun y =>
      ordinateCount (quadraticNorm (quadraticQuintic m ((x : ZMod p),(y : ZMod p)))))).sum)).sum

def goodPrime (m : QuotientModel) (p : ℕ) : Prop :=
  (2*m.twist*m.a*m.b*m.c*m.d*(m.a*m.d-m.b*m.c) : ℤ) % (p : ℤ) ≠ 0

private def countRow (i : Fin 6) (p n₁ n₂ order : ℕ) : Prop :=
  goodPrime (models i) p ∧ fieldCount (models i) p = n₁ ∧
    quadraticCount (models i) p = n₂ ∧ (n₁^2+n₂)/2-p = order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem finite_point_counts :
    (countRow 0 13 12 170 144 ∧ countRow 0 29 30 734 788) ∧
    (countRow 1 13 14 126 148 ∧ countRow 1 19 20 422 392) ∧
    (countRow 2 13 20 170 272 ∧ countRow 2 19 20 294 328) ∧
    (countRow 3 13 20 170 272 ∧ countRow 3 19 20 294 328) ∧
    (countRow 4 13 14 126 148 ∧ countRow 4 19 20 422 392) ∧
    (countRow 5 13 16 170 200 ∧ countRow 5 37 38 1294 1332) := by
  unfold countRow goodPrime
  decide +kernel

/-- Two of the six curves have order divisible by eight at both chosen
primes, but the model at 19 has three distinct finite branch roots. -/
theorem extra_weierstrass_at_nineteen :
    quintic (models 2) (4 : ZMod 19) = 0 ∧ quintic (models 2) (-4 : ZMod 19) = 0 ∧
    quintic (models 3) (3 : ZMod 19) = 0 ∧ quintic (models 3) (-3 : ZMod 19) = 0 := by
  decide +kernel

theorem torsion_arithmetic :
    Nat.gcd 144 788 = 4 ∧ Nat.gcd 148 392 = 4 ∧
    Nat.gcd 272 328 = 8 ∧ Nat.gcd 200 1332 = 4 ∧ 328/8 = 41 ∧
    788 % 13 ≠ 0 ∧ 144 % 29 ≠ 0 ∧ 392 % 13 ≠ 0 ∧ 148 % 19 ≠ 0 ∧
    328 % 13 ≠ 0 ∧ 272 % 19 ≠ 0 ∧ 1332 % 13 ≠ 0 ∧ 200 % 37 ≠ 0 := by
  decide +kernel

#print axioms square_masks
#print axioms finite_point_counts
#print axioms extra_weierstrass_at_nineteen
#print axioms torsion_arithmetic

end MagicSquares.Witness.EdgeSieve.EdgeGenusTwo
