
import MagicSquareResearch.Corner5544

/-! Exact arithmetic of the two remaining Selmer generators. The interpretation
of the signed products as a Cassels pairing is described in Corner5544.md. -/

namespace MagicSquareCorner5544

def roots : Fin 3 → ℤ := ![0, 2175183219209, 58081025406250]
def classA : Fin 3 → ℤ := ![85, -671, -57035]
def classB : Fin 3 → ℤ := ![9997, 44516641, 4453]

def coverA (x : ℤ) : ℤ := 4 * (6326454711885 * x ^ 4 + 10634445800825 * x ^ 3 +
  35005691068656 * x ^ 2 + 22427929215307 * x + 36117219584691)

def coverB (x : ℤ) : ℤ := 4 * (-6716332370979 * x ^ 4 + 29040512703125 * x ^ 3 -
  13432664741958 * x ^ 2 - 29040512703125 * x - 6716332370979)

def formsA (x : ℤ) : Fin 3 → ℤ :=
  ![-601995566249 * x ^ 2 - 2107003185518 * x + 625337717081,
    -190069821095 * x ^ 2 + 482612067476 * x + 647138908661,
    158839043363 * x ^ 2 + 124457067966 * x + 382799769653]

def formsB (x : ℤ) : Fin 3 → ℤ :=
  ![-79490497625 * x ^ 2 - 158980995250 * x + 79490497625,
    1652781053 * x ^ 2 + 1652781053,
    -603815683625 * x ^ 2 + 1207631367250 * x + 603815683625]

/-- The diagonal quadrics with the center coordinate represented by its square. -/
def coverEquations (d : Fin 3 → ℤ) (t2 : ℤ) (z : Fin 3 → ℤ) : Prop :=
  (roots 1 - roots 2) * t2 + d 1 * z 1 ^ 2 - d 2 * z 2 ^ 2 = 0 ∧
  (roots 2 - roots 0) * t2 + d 2 * z 2 ^ 2 - d 0 * z 0 ^ 2 = 0 ∧
  (roots 0 - roots 1) * t2 + d 0 * z 0 ^ 2 - d 1 * z 1 ^ 2 = 0

theorem coverA_identity (x : ℤ) : coverEquations classA (coverA x) (formsA x) := by
  unfold coverEquations classA coverA formsA roots
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem coverB_identity (x : ℤ) : coverEquations classB (coverB x) (formsB x) := by
  unfold coverEquations classB coverB formsB roots
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

-- The two auxiliary coordinates are in cyclic order for each conic.
def tangentPoints : Fin 3 → Fin 3 → ℤ :=
  ![![3, -1672739, 204304], ![14, -281775, -8980675], ![-18, 536239, -1006919]]

def conicCoeffs : Fin 3 → Fin 3 → ℤ :=
  ![![-55905842187041, -671, 57035], ![58081025406250, -57035, -85],
    ![-2175183219209, 85, 671]]

theorem conic_coefficients :
    ∀ i : Fin 3, conicCoeffs i 0 = roots (i + 1) - roots (i + 2) ∧
      conicCoeffs i 1 = classA (i + 1) ∧ conicCoeffs i 2 = -classA (i + 2) ∧
      Nat.gcd (tangentPoints i 0).natAbs
        (Nat.gcd (tangentPoints i 1).natAbs (tangentPoints i 2).natAbs) = 1 := by
  decide +kernel

theorem tangent_points_on_conics :
    ∀ i : Fin 3, (∑ j : Fin 3, conicCoeffs i j * tangentPoints i j ^ 2) = 0 := by
  decide +kernel

/-- The tangent forms omit the corresponding root coordinate. -/
def tangents (t : ℤ) (z : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![conicCoeffs 0 0 * tangentPoints 0 0 * t +
      conicCoeffs 0 1 * tangentPoints 0 1 * z 1 + conicCoeffs 0 2 * tangentPoints 0 2 * z 2,
    conicCoeffs 1 0 * tangentPoints 1 0 * t +
      conicCoeffs 1 1 * tangentPoints 1 1 * z 2 + conicCoeffs 1 2 * tangentPoints 1 2 * z 0,
    conicCoeffs 2 0 * tangentPoints 2 0 * t +
      conicCoeffs 2 1 * tangentPoints 2 1 * z 0 + conicCoeffs 2 2 * tangentPoints 2 2 * z 1]

structure LocalRow where
  p : ℕ
  x : ℤ
  t : ℤ
  precision : ℕ

def bad : List ℕ := [2, 5, 7, 11, 13, 17, 41, 61, 73, 113, 769]

def localA : List LocalRow :=
  [⟨2, 2, 34, 7⟩, ⟨5, 0, 36792, 7⟩, ⟨7, 5, 4907, 5⟩, ⟨11, 0, 462837, 6⟩,
   ⟨13, 1, 40, 3⟩, ⟨17, 0, 4495644513, 8⟩, ⟨41, 0, 93890139990, 7⟩,
   ⟨61, 0, 5122420, 4⟩, ⟨73, 1, 156327, 3⟩, ⟨113, 0, 188000209452402, 7⟩,
   ⟨769, 0, 153541139, 3⟩]

def localB : List LocalRow :=
  [⟨2, 4, 550, 12⟩, ⟨5, 0, 399297, 9⟩, ⟨7, 0, 3633, 5⟩, ⟨11, 10, 3542, 4⟩,
   ⟨13, 0, 16879, 4⟩, ⟨17, 0, 56674065458, 9⟩, ⟨41, 0, 104401358003, 7⟩,
   ⟨61, 0, 928450, 4⟩, ⟨73, 0, 17682450, 4⟩, ⟨113, 0, 39374051170129, 7⟩,
   ⟨769, 0, 191367728886, 4⟩]

def vp (p : ℕ) (z : ℤ) : ℕ := padicValNat p z.natAbs

def henselCheck (cover : ℤ → ℤ) (row : LocalRow) : Bool :=
  let v := vp row.p (2 * row.t)
  (row.t != 0) && decide (v < row.precision) &&
    ((row.t ^ 2 - cover row.x) % (row.p : ℤ) ^ (row.precision + v) == 0)

def tangentPrecision (row : LocalRow) : Bool :=
  (List.finRange 3).all fun i =>
    let L := tangents row.t (formsA row.x) i
    (L != 0) && decide (vp row.p L + 3 ≤ row.precision)

def unitPart (p : ℕ) (n : ℤ) : ℤ := n / (p : ℤ) ^ vp p n

private def sign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

/-- The standard odd-prime and dyadic Hilbert-symbol formulas on the two
unit parts and valuations. This definition records only the arithmetic. -/
def hilbertFormula (p : ℕ) (x y : ℤ) : ℤ :=
  let a := vp p x
  let b := vp p y
  let u := unitPart p x
  let v := unitPart p y
  if p = 2 then
    sign (((u - 1) / 2) * ((v - 1) / 2) + (a : ℤ) * ((v ^ 2 - 1) / 8) +
      (b : ℤ) * ((u ^ 2 - 1) / 8))
  else
    let l (w : ℤ) := if (w % (p : ℤ)) ^ ((p - 1) / 2) % (p : ℤ) = 1 then (1 : ℤ) else -1
    sign ((a * b * ((p - 1) / 2) : ℕ) : ℤ) * l u ^ b * l v ^ a

def localSign (row : LocalRow) : ℤ :=
  ∏ i : Fin 3, hilbertFormula row.p (tangents row.t (formsA row.x) i) (classB i)

theorem local_certificate :
    localA.map LocalRow.p = bad ∧ localB.map LocalRow.p = bad ∧
    localA.all (henselCheck coverA) = true ∧ localB.all (henselCheck coverB) = true ∧
    localA.all tangentPrecision = true ∧
    localA.map localSign = [-1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1] ∧
    (localA.map localSign).prod = -1 := by
  decide +kernel

def torsionClasses : List ℕ := [1, 154, 19994, 769769]

/-- Multiplication of positive squarefree representatives. -/
def classMul (x y : ℕ) : ℕ := x * y / Nat.gcd x y ^ 2

theorem torsion_representatives :
    roots 1 = 769769 * 1681 ^ 2 ∧ roots 2 = 154 * 614125 ^ 2 ∧
      b = 19994 * 79490497625 ^ 2 := by decide +kernel

theorem classes_certificate :
    (survivors.toFinset =
      ([1, 2, 85, 170].flatMap fun c => torsionClasses.map (classMul c)).toFinset) ∧
    (85 ∉ torsionClasses ∧ 9997 ∉ torsionClasses ∧ classMul 85 9997 ∉ torsionClasses) ∧
    IsSquare (classA 0 * classA 1 * classA 2) ∧ IsSquare (classB 0 * classB 1 * classB 2) ∧
    (0 < coverA 0 ∧ 0 < coverB 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · exact (isSquare_iff_exists_sq _).mpr ⟨57035, by decide +kernel⟩
  · exact (isSquare_iff_exists_sq _).mpr ⟨44516641, by decide +kernel⟩

private def affineCount (p : ℕ) : ℕ :=
  (List.range p).foldl (fun acc x => acc + ((List.range p).filter fun y =>
    ((y : ℤ) ^ 2 - ((x : ℤ) ^ 3 + a * (x : ℤ) ^ 2 + b * (x : ℤ))) % (p : ℤ) == 0).length) 0

theorem reduction_certificate :
    (b * b') % 3 ≠ 0 ∧ (b * b') % 23 ≠ 0 ∧ affineCount 3 + 1 = 4 ∧ affineCount 23 + 1 = 28 ∧
    (2 * b ^ 2 * b' * (classA 0 * classA 1 * classA 2) * (classB 0 * classB 1 * classB 2)) ∣
      (bad.prod : ℤ) ^ 32 := by decide +kernel

#print axioms coverA_identity
#print axioms coverB_identity
#print axioms conic_coefficients
#print axioms tangent_points_on_conics
#print axioms local_certificate
#print axioms torsion_representatives
#print axioms classes_certificate
#print axioms reduction_certificate

end MagicSquareCorner5544
