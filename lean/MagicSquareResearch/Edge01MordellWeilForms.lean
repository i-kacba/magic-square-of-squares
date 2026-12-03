import MagicSquareResearch.Edge01MordellWeilCoefficients
import Mathlib.Algebra.MvPolynomial.Basic

/-! Flynn quartics in normalized coordinates for the Edge01 quintic. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
def d0 {K : Type*} [CommRing K] (i j k v : K) : K :=
  76498329600*i^3*j - 73242597120*i^3*v + 73242597120*i^2*j*k - 70123468800*i^2*k*v - 35061734400*i*j^2*v - 70123468800*i*j*k^2 + 67139047360*i*k^2*v + 32139923200*i*v^3 + 35061734400*j^3*k - 67139047360*j*k^3 - 32139923200*j*k*v^2 + 64279846400*k^3*v

def d1 {K : Type*} [CommRing K] (i j k v : K) : K :=
  -19975253760*i^4
   - 76504738464*i^3*k
   + 38249164800*i^2*j^2 - 36621298560*i^2*j*v
   - 109874122523*i^2*k^2 + 35061734400*i^2*v^2 + 146485194240*i*j^2*k
   - 210380197720*i*j*k*v - 70129343592*i*k^3 + 134278094720*i*k*v^2 + 35061734400*j^3*v + 35061734400*j^2*k^2
   - 83923809200*j^2*v^2 - 33569523680*j*k^2*v
   + 32139923200*j*v^3
   - 16784761840*k^4 + 32139923200*k^2*v^2

def d2 {K : Type*} [CommRing K] (i j k v : K) : K :=
  -79901015040*i^3*j + 76498329600*i^3*v - 76498329600*i^2*j*k
   + 73242597120*i^2*k*v + 38249164800*i*j^3 + 73242597120*i*j*k^2
   - 35061734400*i*j*v^2 - 70123468800*i*k^2*v
   - 35061734400*j^2*k*v + 70123468800*j*k^3 - 67139047360*k^3*v + 32139923200*k*v^3

def d3 {K : Type*} [CommRing K] (i j k v : K) : K :=
  20864346048*i^4 + 79901015040*i^3*k + 39950507520*i^2*j^2 - 114747494400*i^2*j*v
   + 114747494400*i^2*k^2 + 36621298560*i^2*v^2 - 73242597120*i*j*k*v + 73242597120*i*k^3 + 9562291200*j^4
   + 36621298560*j^2*k^2 - 105185203200*j*k^2*v + 17531846332*k^4 + 33569523680*k^2*v^2 + 8034980800*v^4

def surface {K : Type*} [CommRing K] (i j k v : K) : K :=
  2822400*i^4 + 10809120*i^3*k
   - 5174400*i^2*j*v + 15523489*i^2*k^2 - 10348800*i*j^2*k
   + 9908360*i*j*k*v + 9908360*i*k^3 - 9486400*i*k*v^2
   + 2371600*j^2*v^2 - 4743200*j*k^2*v
   + 2371600*k^4

abbrev factor : ℚ := 8034980800

def delta {K : Type*} [CommRing K] (u : Fin 4 → K) : Fin 4 → K :=
  ![d0 (u 0) (u 1) (u 2) (u 3),d1 (u 0) (u 1) (u 2) (u 3),
    d2 (u 0) (u 1) (u 2) (u 3),d3 (u 0) (u 1) (u 2) (u 3)]

def form : Fin 4 → MvPolynomial (Fin 4) ℚ := delta MvPolynomial.X

theorem form_eval (v : Fin 4 → ℚ) (j : Fin 4) : (form j).eval v=delta v j := by
  fin_cases j <;> simp [form,delta,d0,d1,d2,d3,map_ofNat]

def derivativeAt (x : ℚ) := 23100*x^4-28953*x^2+5040

theorem theta_values (x : ℚ) :
    delta ![0,1,x,x^2]=factor •
      ![4*modelValue x/4620,(4*modelValue x/4620)*(2*x),(4*modelValue x/4620)*x^2,
        (derivativeAt x/4620)^2+(4*modelValue x/4620)*fourth (2*x) (x^2) 0] := by
  funext j
  fin_cases j <;> simp [delta,d0,d1,d2,d3,modelValue,fourth,derivativeAt,factor,Pi.smul_apply] <;> ring

theorem delta_scale (c : ℚ) (v : Fin 4 → ℚ) : delta (c • v)=c^4 • delta v := by
  funext j
  fin_cases j <;> simp [delta,d0,d1,d2,d3,Pi.smul_apply] <;> ring

theorem branch_values (s : ℚ) :
    delta ![s,s^2,0,5040/4620]=((5040/4620:ℚ)^2) • delta ![0,1,s,s^2] := by
  funext j
  fin_cases j <;> simp [delta,d0,d1,d2,d3,Pi.smul_apply] <;> ring

theorem at_origin : delta (![0,0,0,1] : Fin 4 → ℚ)=factor • ![0,0,0,1] := by
  funext j
  fin_cases j <;> decide +kernel

#print axioms theta_values
#print axioms branch_values
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
