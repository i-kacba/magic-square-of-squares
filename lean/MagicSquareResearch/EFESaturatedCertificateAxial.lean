import MagicSquareResearch.EFESaturatedCertificateAxialTerms

/-! Exact axial saturation before reduction modulo an auxiliary integer. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def axisKind (first s t v : Bool) : Option Bool :=
  if first then (if v == s then some (t != s) else none)
  else if v then some (!t) else none

private def frame {R : Type*} [CommRing R] (first : Bool) (A U C V : R) : Fin 4 → R :=
  if first then ![U^4*V^2, U^4*C^2, A^3*U*C*V, A^4*C^2]
  else ![U^4*V^2, A^4*C^2, A*U^3*C*V, A^4*V^2]

private def cross {R : Type*} [CommRing R] (first s t v : Bool) (A U C V : R) : R :=
  let z := frame first A U C V
  let w := frame first U A V C
  (w 0 + signed s (w 1) - signed t (w 2)) * (z 0 - signed s (z 1) - signed v (z 3)) -
  (z 0 + signed s (z 1) - signed t (z 2)) * (w 0 - signed s (w 1) - signed v (w 3))

private theorem cross_factor {R : Type*} [CommRing R] (first s t v : Bool) (A U C V : R) :
    cross first s t v A U C V =
      match axisKind first s t v with
      | none => cross first s t v A U C V
      | some im => (if im then A*C-U*V else A*C+U*V) * quotient first s t v A U C V := by
  cases first <;> cases s <;> cases t <;> cases v <;>
    simp [axisKind, cross, frame, quotient, signed, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem cross_eq (first s t v : Bool) (a c : G) :
    let S := errorPlus (columns first a c) s t
    let T := errorMinus (columns first a c) s v
    star S*T - S*star T = cross first s t v (a^2) ((star a)^2) (c^2) ((star c)^2) := by
  cases first <;> cases s <;> cases t <;> cases v <;>
    simp [cross, frame, columns, errorPlus, errorMinus, signed, star_mul, star_pow,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

def cofactor (first s t v : Bool) (a c : G) : ℤ :=
  match axisKind first s t v with
  | none => det first s t v a c
  | some im =>
    let e := quotient first s t v (a^2) ((star a)^2) (c^2) ((star c)^2)
    if im then e.re else e.im

private theorem cross_im (S T : G) : (star S*T-S*star T).im = 2*proj S T := by
  simp [proj, Zsqrtd.im_mul]
  ring

private theorem axis_prod_im (z Q : G) (im : Bool) :
    ((if im then z-star z else z+star z)*Q).im =
      2 * (if im then z.im*Q.re else z.re*Q.im) := by
  cases im <;> simp [Zsqrtd.im_mul] <;> ring

theorem det_factor (first s t v : Bool) (a c : G) :
    det first s t v a c = axisValue (axisKind first s t v) a c * cofactor first s t v a c := by
  cases h : axisKind first s t v with
  | none => simp [axisValue, cofactor, h]
  | some im =>
    have H := (cross_eq first s t v a c).trans (cross_factor first s t v (a^2) ((star a)^2) (c^2) ((star c)^2))
    rw [h] at H
    dsimp only at H
    rw [← mul_pow a c, ← mul_pow (star a) (star c), ← star_mul, ← star_pow] at H
    rw [mul_comm c a] at H
    have e := congrArg Zsqrtd.im H
    rw [cross_im, axis_prod_im] at e
    change 2 * det first s t v a c = _ at e
    cases im <;> simp [axisValue, cofactor, h] at e ⊢ <;> linarith

private theorem map_quotient {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (first s t v : Bool) (A U C V : R) :
    f (quotient first s t v A U C V) = quotient first s t v (f A) (f U) (f C) (f V) := by
  cases first <;> cases s <;> cases t <;> cases v <;> simp [quotient, map_ofNat]

private theorem det_congr (m : ℕ) (first s t v : Bool) {a A c C : G}
    (ha : EFEProjective.reduce m a = EFEProjective.reduce m A)
    (hc : EFEProjective.reduce m c = EFEProjective.reduce m C) :
    (det first s t v a c : ZMod m) = (det first s t v A C : ZMod m) := by
  have H (j : Fin 4) : EFEProjective.reduce m (columns first a c j) =
      EFEProjective.reduce m (columns first A C j) := by
    cases first <;> fin_cases j <;> simp [columns, ha, hc, Matrix.cons_val_two, Matrix.cons_val_three]
  change (EFEProjective.reduce m (star (errorPlus (columns first a c) s t) *
    errorMinus (columns first a c) s v)).im =
      (EFEProjective.reduce m (star (errorPlus (columns first A C) s t) *
        errorMinus (columns first A C) s v)).im
  cases s <;> cases t <;> cases v <;> simp [errorPlus, errorMinus, signed, H]

theorem cofactor_congr (m : ℕ) (first s t v : Bool) {a A c C : G}
    (ha : EFEProjective.reduce m a = EFEProjective.reduce m A)
    (hc : EFEProjective.reduce m c = EFEProjective.reduce m C) :
    (cofactor first s t v a c : ZMod m) = (cofactor first s t v A C : ZMod m) := by
  cases h : axisKind first s t v with
  | none => simpa [cofactor, h] using det_congr m first s t v ha hc
  | some im =>
    have H : EFEProjective.reduce m (quotient first s t v (a^2) ((star a)^2) (c^2) ((star c)^2)) =
        EFEProjective.reduce m (quotient first s t v (A^2) ((star A)^2) (C^2) ((star C)^2)) := by
      simp only [map_quotient, map_pow, EFEProjective.reduce_star, ha, hc]
    cases im
    · simpa [cofactor, h] using congrArg QuadraticAlgebra.im H
    · simpa [cofactor, h] using congrArg QuadraticAlgebra.re H

#print axioms det_factor
#print axioms cofactor_congr
end ThreePrimeResidual.EFESaturatedCertificate
