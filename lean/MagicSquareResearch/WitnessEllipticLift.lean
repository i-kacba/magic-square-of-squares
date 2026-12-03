import MagicSquareResearch.WitnessElliptic
import Mathlib.Data.Rat.Sqrt

/-! The dynamic horizontal secant family and an exact constructive control.
The third parent is the double of the secant sum. -/

namespace MagicSquares.Witness.Elliptic

/-- The collinear doubled-points construction would make 3 a square:
the square of the secant slope is the sum of the three abscissae. -/
theorem collinear_doubles_no_progression {x₀ x₁ x₂ slope root : ℚ}
    (hs : slope^2 = x₀+x₁+x₂) (hr : x₁ = root^2) (hn : root ≠ 0)
    (hap : x₀+x₂ = 2*x₁) : False := by
  have h : slope^2 = 3*root^2 := by linarith only [hs, hr, hap]
  have h3 : IsSquare (3 : ℚ) := by
    refine ⟨slope / root, ?_⟩
    field_simp
    nlinarith only [h]
  exact (by decide +kernel : ¬ IsSquare (3 : ℚ)) h3

structure HorizontalData (R : Type) where
  l : R
  a : R
  b : R
  e : R
  k : R

def horizontalData {R : Type} [CommRing R] (n d : R) : HorizontalData R :=
  let h := n^2+n*d+d^2
  let u := n^2-d^2
  let v := -n*(n+2*d)
  let w := d*(2*n+d)
  ⟨4*h^4, (u^2+h^2)^2, (v^2+h^2)^2, (w^2+h^2)^2, 4*h*u*(u^2-h^2)⟩

def fourthDenominator {R : Type} [CommRing R] (f : HorizontalData R) : R :=
  4*f.e*(f.e^2-f.k^2)

def fourthNumerator {R : Type} [CommRing R] (f : HorizontalData R) : R :=
  (f.e^2+f.k^2)^2

def abscissaNumerators {R : Type} [CommRing R] (f : HorizontalData R) : Fin 3 → R :=
  ![f.a*fourthDenominator f, f.b*fourthDenominator f, fourthNumerator f]

def progressionResidual {R : Type} [CommRing R] (n d : R) (middle : Fin 3) : R :=
  let f := abscissaNumerators (horizontalData n d)
  3*f middle - f 0 - f 1 - f 2

private theorem projective_mod_seven :
    ∀ (n d : ZMod 7) (middle : Fin 3), progressionResidual n d middle = 0 →
      n = 0 ∧ d = 0 := by decide +kernel

theorem primitive_progression_residual_ne_zero (n : ℤ) (d : ℕ)
    (h : n.natAbs.Coprime d) (middle : Fin 3) :
    progressionResidual n (d : ℤ) middle ≠ 0 := by
  intro hz
  have reduction (n d : ℤ) (middle : Fin 3) :
      ((progressionResidual n d middle : ℤ) : ZMod 7) =
        progressionResidual (n : ZMod 7) (d : ZMod 7) middle := by
    fin_cases middle <;>
      simp [progressionResidual, abscissaNumerators, fourthDenominator, fourthNumerator,
        horizontalData]
  have hmod : progressionResidual (n : ZMod 7) (d : ZMod 7) middle = 0 := by
    rw [← Int.cast_natCast, ← reduction, hz, Int.cast_zero]
  obtain ⟨hn, hd⟩ := projective_mod_seven _ _ _ hmod
  have hnd : 7 ∣ n.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp hn)
  have hdd : 7 ∣ d := (ZMod.natCast_eq_zero_iff d 7).mp hd
  have H := Nat.dvd_gcd hnd hdd
  rw [h.gcd_eq_one] at H
  exact (by decide : ¬ (7 : ℕ) ∣ 1) H

def familyDenominator (t : ℚ) : ℤ :=
  let f := horizontalData t.num (t.den : ℤ)
  f.l * fourthDenominator f

/-- In the order of the parents `P, Q, 2(P+Q)`, these are the doubled
abscissae after clearing the rational parameter denominator. -/
def familyAbscissae (t : ℚ) (i : Fin 3) : ℚ :=
  ((abscissaNumerators (horizontalData t.num (t.den : ℤ)) i : ℤ) : ℚ) /
    (familyDenominator t : ℚ)

theorem no_progression_in_horizontal_double_secant (t : ℚ) (middle : Fin 3)
    (hD : familyDenominator t ≠ 0) :
    3*familyAbscissae t middle ≠
      familyAbscissae t 0 + familyAbscissae t 1 + familyAbscissae t 2 := by
  intro ha
  have hq : (familyDenominator t : ℚ) ≠ 0 := by exact_mod_cast hD
  have hd : ((progressionResidual t.num (t.den : ℤ) middle : ℤ) : ℚ) /
      (familyDenominator t : ℚ) = 0 := by
    simp only [progressionResidual, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_div,
      mul_div_assoc]
    change 3*familyAbscissae t middle - familyAbscissae t 0 -
      familyAbscissae t 1 - familyAbscissae t 2 = 0
    linarith only [ha]
  have hz : progressionResidual t.num (t.den : ℤ) middle = 0 := by
    exact_mod_cast (div_eq_zero_iff.mp hd).resolve_right hq
  exact primitive_progression_residual_ne_zero t.num t.den t.reduced middle hz

private def nearRoots : Fin 3 → Fin 3 → ℕ :=
  ![![2319826, 5079619, 1131359], ![3879709, 2579761, 3279754], ![3468481, 79994, 4519661]]

theorem e210_double_secant_lift :
    OnCurve 210 (-90) 1800 ∧ OnCurve 210 240 1800 ∧
    OnCurve 210 (-150) (-1800) ∧ OnCurve 210 (1369/4) (39997/8) ∧
    ((1800-1800 : ℚ)/(240-(-90)))^2-(-90)-240 = -150 ∧
    doubledX 210 (-150) (-1800) = 1369/4 ∧
    (∀ i j, (nearRoots i j : ℚ)^2 =
      (159988 : ℚ)^2 * board (doubledX 210 (-90) 1800)
        (doubledX 210 (1369/4) (39997/8)) (doubledX 210 240 1800) 210 i j) ∧
    (∀ i j, 0 < nearRoots i j) ∧ nearRoots.Injective2 ∧
    (∀ i, ∑ j, (nearRoots i j)^2 = 32464095042318) ∧
    (∀ j, ∑ i, (nearRoots i j)^2 = 32464095042318) ∧
    (nearRoots 0 0)^2+(nearRoots 1 1)^2+(nearRoots 2 2)^2 = 32464095042318 ∧
    (nearRoots 0 2)^2+(nearRoots 1 1)^2+(nearRoots 2 0)^2 = 19965500451363 := by
  unfold OnCurve Function.Injective2
  decide +kernel

private def controlRoots : Fin 3 → Fin 3 → ℕ :=
  ![![58, 127, 46], ![97, 74, 82], ![94, 2, 113]]

/-- The horizontal secant produces the Sallows control via the same lift. -/
theorem e210_secant_control :
    (∀ i j, (controlRoots i j : ℚ)^2 =
      16 * board (doubledX 210 (-90) 1800)
        (doubledX 210 (-150) (-1800)) (doubledX 210 240 1800) 210 i j) ∧
    (∀ i j, 0 < controlRoots i j) ∧ controlRoots.Injective2 ∧
    (∀ i, ∑ j, (controlRoots i j)^2 = 21609) ∧
    (∀ j, ∑ i, (controlRoots i j)^2 = 21609) ∧
    (controlRoots 0 0)^2+(controlRoots 1 1)^2+(controlRoots 2 2)^2 = 21609 ∧
    (controlRoots 0 2)^2+(controlRoots 1 1)^2+(controlRoots 2 0)^2 = 16428 := by
  unfold Function.Injective2
  decide +kernel

private def torsionClasses : Fin 4 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![-1, -210, 210], ![210, 2, 420], ![-210, -420, 2]]

private def seedClasses (p q : Bool) (i : Fin 3) : ℚ :=
  (if p then ![(-90 : ℚ), -300, 120] i else 1) *
  (if q then ![(240 : ℚ), 30, 450] i else 1)

/-- This is the finite squareclass check in the usual split two-descent
certificate for the two E_210 parent points. -/
theorem e210_seed_squareclass_certificate :
    ∀ (p q : Bool), (p = true ∨ q = true) → ∀ t : Fin 4,
      ¬ ∀ i : Fin 3, IsSquare (seedClasses p q i * torsionClasses t i) := by
  decide +kernel

#print axioms collinear_doubles_no_progression
#print axioms no_progression_in_horizontal_double_secant
#print axioms e210_double_secant_lift
#print axioms e210_secant_control
#print axioms e210_seed_squareclass_certificate

end MagicSquares.Witness.Elliptic
