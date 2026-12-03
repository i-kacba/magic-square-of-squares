import MagicSquareResearch.MixedKummerDuplicationCharts
import Mathlib.Algebra.MvPolynomial.Basic

/-! E. V. Flynn's Appendix C quartics specialized to
y²=x⁵-16x⁴+126x³+80x²+x. Coordinates are 1, s, p, k4 in that order. -/
namespace MagicSquareCenter.MixedKummerDuplication
open Polynomial MixedCantorLog MixedCantorGeometry MixedMumfordNormal MixedMordellWeil
noncomputable section

def delta1 {R : Type*} [CommRing R] (a b c d : R) : R :=
  -64*a^4 + 8*a^3*b + 504*a^3*d - 504*a^2*b*c + 128*a^2*c^2
    - 8*a^2*c*d + 320*a^2*d^2 - 4*a*b^2*d - 8*a*b*c^2 - 640*a*b*c*d
    - 504*a*c^2*d + 4*a*d^3 + 4*b^3*c + 320*b^2*c^2 + 504*b*c^3
    - 4*b*c*d^2 - 64*c^4 + 8*c^3*d

def delta2 {R : Type*} [CommRing R] (a b c d : R) : R :=
  126*a^4 - 95240*a^3*c + 4*a^2*b^2 + 25472*a^2*b*c + 252*a^2*b*d
    + 13332212*a^2*c^2 - 121216*a^2*c*d + 4*a^2*d^2 - 1008*a*b^2*c - 128*a*b^2*d
    - 121216*a*b*c^2 - 179224*a*b*c*d + 640*a*b*d^2 - 95240*a*c^3 + 25472*a*c^2*d
    - 1008*a*c*d^2 + 4*b^3*d + 4*b^2*c^2 + 640*b^2*c*d + 630*b^2*d^2
    + 252*b*c^2*d - 128*b*c*d^2 + 4*b*d^3 + 126*c^4 + 4*c^2*d^2

def delta3 {R : Type*} [CommRing R] (a b c d : R) : R :=
  320*a^4 + 504*a^3*b + 8*a^3*d - 64*a^2*b^2 - 8*a^2*b*c
    - 640*a^2*c^2 - 504*a^2*c*d + 4*a*b^3 - 504*a*b*c^2 + 128*a*b*c*d
    - 4*a*b*d^2 - 8*a*c^2*d - 4*b^2*c*d + 8*b*c^3 + 320*c^4
    + 504*c^3*d - 64*c^2*d^2 + 4*c*d^3

def delta4 {R : Type*} [CommRing R] (a b c d : R) : R :=
  20994*a^4 - 640*a^3*b - 504*a^3*c + 128*a^3*d - 252*a^2*b^2
    - 12*a^2*b*d + 12*a^2*c^2 - 252*a^2*d^2 + 504*a*b*c*d - 504*a*c^3
    + b^4 - 252*b^2*c^2 + 128*b*c^3 - 12*b*c^2*d + 20994*c^4
    - 640*c^3*d - 252*c^2*d^2 + d^4

def surface {R : Type*} [CommRing R] (a b c d : R) : R :=
  a^4 - 252*a^3*c + 64*a^2*b*c - 2*a^2*b*d + 20998*a^2*c^2
    - 320*a^2*c*d - 4*a*b^2*c - 320*a*b*c^2 - 252*a*b*c*d - 252*a*c^3
    + 64*a*c^2*d - 4*a*c*d^2 + b^2*d^2 - 2*b*c^2*d + c^4

def delta {R : Type*} [CommRing R] (v : Fin 4 → R) : Fin 4 → R :=
  ![delta1 (v 0) (v 1) (v 2) (v 3),delta2 (v 0) (v 1) (v 2) (v 3),
    delta3 (v 0) (v 1) (v 2) (v 3),delta4 (v 0) (v 1) (v 2) (v 3)]

def form : Fin 4 → MvPolynomial (Fin 4) ℚ := delta MvPolynomial.X

theorem form_eval (v : Fin 4 → ℚ) (j : Fin 4) :
    (form j).eval v=delta v j := by
  fin_cases j <;> simp [form,delta,delta1,delta2,delta3,delta4,map_ofNat]

theorem surface_chart {A : Chart} (H : Semi A) (d : A.u.natDegree≤2) :
    surface (coordinates A 0) (coordinates A 1) (coordinates A 2) (coordinates A 3)=0 := by
  by_cases h : A.u.natDegree=2
  · let s := -A.u.coeff 1
    let p := A.u.coeff 0
    let a := A.v.coeff 0
    let b := A.v.coeff 1
    obtain ⟨R,S⟩ := chart_relations H h
    change rem0 s p=a^2-p*b^2 at R
    change rem1 s p=2*a*b+s*b^2 at S
    simp only [coordinates,if_pos h]
    change surface 1 s p (fourth s p b)=0
    have I : surface 1 s p (fourth s p b)=(rem1 s p-s*b^2)^2-4*b^2*(rem0 s p+p*b^2) := by
      unfold surface fourth rem1 rem0; ring
    rw [I,R,S]; ring
  · by_cases j : A.u.natDegree=1 <;> simp [coordinates,h,j,surface] <;> ring

def derivative {R : Type*} [CommRing R] (x : R) := 5*x^4-64*x^3+378*x^2+160*x+1

/-- The projective quartics on the theta divisor, including the point above
a branch root. The tangent fourth coordinate is kept denominator free. -/
theorem theta_values {R : Type*} [CommRing R] (x : R) :
    delta ![0,1,x,x^2]=![4*mixedModel x,4*mixedModel x*(2*x),4*mixedModel x*x^2,
      (derivative x)^2+4*mixedModel x*(fourth (2*x) (x^2) 0)] := by
  funext j; fin_cases j <;> simp [delta,delta1,delta2,delta3,delta4,mixedModel,fourth,derivative] <;> ring

theorem at_origin : delta (![0,0,0,1] : Fin 4 → ℚ)=![0,0,0,1] := by
  funext j; fin_cases j <;> decide +kernel

#print axioms surface_chart
#print axioms theta_values
end
end MagicSquareCenter.MixedKummerDuplication
