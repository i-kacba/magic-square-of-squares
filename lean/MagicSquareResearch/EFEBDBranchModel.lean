import MagicSquareResearch.EFEBDBranchQuartic
import MagicSquareResearch.EFEBDBranchCoeffs

/-! The two cleared Laurent determinants and their exact quartics in y. -/

namespace EFEBDBranch
open Polynomial

/-- False selects B and true selects D. Each of the four factors has
already been multiplied by the same denominator x²y. -/
def clearedDet {R : Type*} [CommRing R] (isD : Bool) (s t v x y : R) : R :=
  if isD then
    (x^4*y^2 + s*y^2 - t*x^3*y) * (1 - s*x^4 - v*x^4*y^2) -
    (1 + s*x^4 - t*x*y) * (x^4*y^2 - s*y^2 - v)
  else
    (x^4*y^2 + s*x^4 - t*x) * (1 - s*y^2 - v*x^4*y) -
    (1 + s*y^2 - t*x^3*y^2) * (x^4*y^2 - s*x^4 - v*y)

def sign (isNegative : Bool) : ℤ := if isNegative then -1 else 1

structure Five (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R

def Five.map {R S : Type*} (f : R → S) (q : Five R) : Five S :=
  ⟨f q.a, f q.b, f q.c, f q.d, f q.e⟩

/-- Ascending x-coefficients of the five y-coefficients, padded to degree eight. -/
def modelLists (isD : Bool) (s t v : ℤ) : Five (List ℤ) :=
  if isD then
    ⟨[0,0,0,0,-s*v,0,0,0,-v],
      [0,-s*t,0,0,0,t,0,t*v,0],
      [2*s,0,0,0,0,0,0,0,-2*s],
      [0,-t*v,0,-t,0,0,0,s*t,0],
      [v,0,0,0,s*v,0,0,0,0]⟩
  else
    ⟨[0,0,0,0,-2*s,0,0,t,0],
      [s*v,0,0,-t*v,0,0,0,0,-v],
      [0,s*t,0,0,0,0,0,-s*t,0],
      [v,0,0,0,0,t*v,0,0,-s*v],
      [0,-t,0,0,2*s,0,0,0,0]⟩

noncomputable def model (isD s t v : Bool) : Five ℤ[X] :=
  (modelLists isD (sign s) (sign t) (sign v)).map Coeffs.poly

noncomputable def equation {R : Type*} [CommRing R] (isD s t v : Bool) : (R[X])[X] :=
  let q := (model isD s t v).map (fun c => c.map (Int.castRingHom R))
  quartic q.a q.b q.c q.d q.e

theorem quartic_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d e : R) (y : S) :
    (quartic a b c d e).eval₂ f y = f a*y^4 + f b*y^3 + f c*y^2 + f d*y + f e := by
  simp [quartic, eval₂_monomial]

/-- Evaluating the represented quartic gives exactly the cleared determinant. -/
theorem equation_cleared {R : Type*} [CommRing R] (isD s t v : Bool) (x y : R) :
    (equation isD s t v : (R[X])[X]).eval₂
      (Polynomial.eval₂RingHom (RingHom.id R) x) y =
      clearedDet isD (sign s : R) (sign t : R) (sign v : R) x y := by
  unfold equation
  rw [quartic_eval]
  cases isD <;>
    simp [model, modelLists, Five.map, clearedDet, Coeffs.poly] <;> ring

noncomputable def discPolynomial (isD s t v : Bool) : ℤ[X] :=
  let q := model isD s t v
  discr27 q.a q.b q.c q.d q.e

theorem model_leading_ne_zero (isD s t v : Bool) : (model isD s t v).a ≠ 0 := by
  intro h
  have he := congrArg (fun p : ℤ[X] => p.coeff (if isD then 8 else 7)) h
  cases isD <;> cases t <;> cases v <;>
    norm_num [model, Five.map, modelLists, sign] at he

/-- Exact discriminant of the indicated quartic over Q[x], up to the
nonzero scalar 27. -/
theorem equation_discr27 (isD s t v : Bool) :
    27*(equation isD s t v : (ℚ[X])[X]).discr =
      (discPolynomial isD s t v).map (Int.castRingHom ℚ) := by
  let q := model isD s t v
  let f := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have ha : f q.a ≠ 0 := by
    intro h
    apply model_leading_ne_zero isD s t v
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa [f] using h
  change 27*(quartic (f q.a) (f q.b) (f q.c) (f q.d) (f q.e)).discr =
    f (discr27 q.a q.b q.c q.d q.e)
  rw [quartic_discr27 ha]
  simp [discr27, invariantI, invariantJ, map_ofNat]

end EFEBDBranch
