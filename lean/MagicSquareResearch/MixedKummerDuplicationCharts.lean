import MagicSquareResearch.MixedMordellWeilCoordinates

/-! Equations of a quadratic Mumford chart, valid also at a double abscissa. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedMordellWeil
noncomputable section

def rem0 {B : Type*} [CommRing B] (s p : B) :=
  -p*(s^3-2*s*p-16*s^2+16*p+126*s+80)
def rem1 {B : Type*} [CommRing B] (s p : B) :=
  s^4-3*s^2*p+p^2-16*s^3+32*s*p+126*s^2-126*p+80*s+1

/-- Remainders of f-v² on division by X²-sX+p. No abscissa difference is inverted. -/
theorem chart_relations {A : Chart} (H : Semi A) (deg : A.u.natDegree=2) :
    let s := -A.u.coeff 1
    let p := A.u.coeff 0
    let a := A.v.coeff 0
    let b := A.v.coeff 1
    rem0 s p=a^2-p*b^2 ∧ rem1 s p=2*a*b+s*b^2 := by
  let s := -A.u.coeff 1
  let p := A.u.coeff 0
  let a := A.v.coeff 0
  let b := A.v.coeff 1
  let L : ℚ[X] := C (rem0 s p-a^2+p*b^2)+C (rem1 s p-2*a*b-s*b^2)*X
  let q : ℚ[X] := X^3+C (s-16)*X^2+C (s^2-16*s+126-p)*X+C (s^3-16*s^2+126*s+80-2*s*p+16*p-b^2)
  have U : A.u=X^2-C s*X+C p := by simpa [s,p] using monic_quadratic_eq H.1 deg
  have V : A.v=C b*X+C a := eq_X_add_C_of_natDegree_le_one (by have := semi_natDegree H (by omega); omega)
  have E : curve-A.v^2=A.u*q+L := by
    rw [U,V]; apply Polynomial.funext; intro x
    simp [q,L,rem0,rem1,curve_eval,MixedPairHalf.D]
    ring
  have D : A.u∣L := (dvd_add_right (dvd_mul_right A.u q)).mp (E ▸ H.2.2)
  have le : L.natDegree≤1 := (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; decide)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have Z := eq_zero_of_dvd_of_natDegree_lt D (by omega)
  let A0 := rem0 s p-a^2+p*b^2
  let A1 := rem1 s p-2*a*b-s*b^2
  have zl : C A0+C A1*X=(0:ℚ[X]) := Z
  have R := congrArg (eval (0:ℚ)) zl
  have S := congrArg (eval (1:ℚ)) zl
  simp only [eval_add,eval_C,eval_mul,eval_X,eval_zero,mul_zero,add_zero,mul_one] at R S
  change rem0 s p=a^2-p*b^2 ∧ rem1 s p=2*a*b+s*b^2
  dsimp only [A0,A1] at R S
  exact ⟨by linear_combination R,by linear_combination S-R⟩

#print axioms chart_relations
end
end MagicSquareCenter.MixedKummerDuplication
