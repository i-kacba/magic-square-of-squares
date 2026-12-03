import MagicSquareResearch.Edge01AbelMumfordDisks
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Model 01 in the localization of the integral disk ring at 43. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Cantor Edge01SquareDisk
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "T" => (PowerSeries.X : Series)

def uniformizer43 : Series := PowerSeries.C (43:O)
abbrev BoundedDisk43 := Localization.Away uniformizer43
abbrev DiskField43 := FractionRing BoundedDisk43

private theorem uniformizer43_ne_zero : uniformizer43≠0 := by
  intro H
  have E := congrArg PowerSeries.constantCoeff H
  simpa [uniformizer43] using E

instance : IsDomain BoundedDisk43 := IsLocalization.Away.isDomain _ uniformizer43_ne_zero

def includeSeries43 : Series →+* BoundedDisk43 := algebraMap Series BoundedDisk43

theorem includeSeries43_injective : Function.Injective includeSeries43 :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors uniformizer43_ne_zero)

private theorem constant_unit (u : O⁰) : IsUnit ((includeSeries43.comp PowerSeries.C) u) := by
  obtain ⟨u,hu⟩ := u
  change IsUnit (includeSeries43 (PowerSeries.C u))
  have un : u≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hu
  have E := congrArg (includeSeries43.comp PowerSeries.C) (PadicInt.unitCoeff_spec un)
  change includeSeries43 (PowerSeries.C u)=
    (includeSeries43.comp PowerSeries.C) ((PadicInt.unitCoeff un:O)*(43:O)^u.valuation) at E
  rw [E,map_mul,map_pow]
  exact ((PadicInt.unitCoeff un).isUnit.map _).mul
    ((IsLocalization.Away.algebraMap_isUnit (S:=BoundedDisk43) uniformizer43).pow _)

def diskScalar43 : K →+* BoundedDisk43 := IsLocalization.lift (S:=K) constant_unit
def rationalScalar43 : ℚ →+* BoundedDisk43 := diskScalar43.comp (Rat.castHom K)

theorem diskScalar43_integral (u : O) : diskScalar43 (u:K)=includeSeries43 (PowerSeries.C u) :=
  IsLocalization.lift_eq (S:=K) constant_unit u

def diskFactor43 (q : O) : BoundedDisk43 := includeSeries43 (T-PowerSeries.C q)

theorem diskFactor43_ne_zero (q : O) : diskFactor43 q≠0 := by
  intro E
  have H := includeSeries43_injective (E.trans (map_zero includeSeries43).symm)
  have C := congrArg (PowerSeries.coeff (R:=O) 1) H
  simp [PowerSeries.coeff_X] at C

abbrev diskFrac43 := algebraMap BoundedDisk43 DiskField43

structure FiniteDisk43 where
  x : Series
  y : Series
  equation : y^2=aeval x (curvePolynomial O)

def OrdinaryChart.finiteDisk (P : OrdinaryChart) : FiniteDisk43 := ⟨1+T,P.Y,P.equation⟩
def BranchChart.finiteDisk (W : BranchChart) : FiniteDisk43 := ⟨W.x,T,W.equation.symm⟩

def diskEval43 (x : Series) : ℚ[X] →+* BoundedDisk43 :=
  eval₂RingHom rationalScalar43 (includeSeries43 x)

theorem diskEval_integral (x : Series) (p : R[X]) :
    diskEval43 x (p.map rational)=includeSeries43 (aeval x (p.map integral)) := by
  change (p.map rational).eval₂ rationalScalar43 (includeSeries43 x)=_
  rw [eval₂_map,aeval_def,hom_eval₂,eval₂_map]
  congr 1
  apply RingHom.ext
  intro a
  change diskScalar43 (((a:ℚ):K))=includeSeries43 (PowerSeries.C (integral a))
  rw [←integral_exact,diskScalar43_integral]

private theorem diskEval_curve (x : Series) :
    diskEval43 x curve=includeSeries43 (aeval x (curvePolynomial O)) := by
  change diskEval43 x (curvePolynomial ℚ)=_
  rw [←map_curve rational,diskEval_integral,map_curve]

def FiniteDisk43.restrict (S : FiniteDisk43) : Affine →+* BoundedDisk43 :=
  letI : Algebra ℚ[X] BoundedDisk43 := (diskEval43 S.x).toAlgebra
  (QuadraticAlgebra.lift (R:=ℚ[X]) (a:=curve) (b:=0)
    ⟨includeSeries43 S.y,by
      change includeSeries43 S.y*includeSeries43 S.y=
        diskEval43 S.x curve*1+diskEval43 S.x 0*includeSeries43 S.y
      rw [mul_one,map_zero,zero_mul,add_zero,←map_mul,←pow_two,S.equation,diskEval_curve]⟩).toRingHom

theorem FiniteDisk43.restrict_base (S : FiniteDisk43) (p : ℚ[X]) :
    S.restrict (base p)=diskEval43 S.x p := by
  let : Algebra ℚ[X] BoundedDisk43 := (diskEval43 S.x).toAlgebra
  unfold FiniteDisk43.restrict
  exact AlgHom.commutes _ p

theorem FiniteDisk43.restrict_Y (S : FiniteDisk43) : S.restrict ordinate=includeSeries43 S.y := by
  change (diskEval43 S.x 0)*1+(diskEval43 S.x 1)*includeSeries43 S.y=_
  simp

theorem FiniteDisk43.map_mumford (S : FiniteDisk43) (A : IntegralChart) :
    (mumford A.exact).map S.restrict =
      (Ideal.span {aeval S.x (A.u.map integral),S.y-aeval S.x (A.v.map integral)}:Ideal Series).map
        includeSeries43 := by
  simp only [mumford,Ideal.map_span,Set.image_pair,S.restrict_base,S.restrict_Y,map_sub,
    IntegralChart.exact,diskEval_integral]

private theorem diskEval_X (x : Series) : diskEval43 x X=includeSeries43 x :=
  eval₂_X _ _

private theorem diskEval_C (x : Series) (q : ℚ) : diskEval43 x (C q)=diskScalar43 (q:K) :=
  eval₂_C _ _

theorem FiniteDisk43.map_point (S : FiniteDisk43) {x y : ℚ} {r s : O}
    (xr : (r:K)=(x:K)) (ys : (s:K)=(y:K)) :
    (pointIdeal x y).map S.restrict =
      (Ideal.span {S.x-PowerSeries.C r,S.y-PowerSeries.C s}:Ideal Series).map includeSeries43 := by
  simp only [pointIdeal,Ideal.map_span,Set.image_pair,S.restrict_base,S.restrict_Y,map_sub,
    diskEval_X,diskEval_C,←xr,←ys,diskScalar43_integral]

theorem FiniteDisk43.restrict_parameter (S : FiniteDisk43) {x : ℚ} {r : O}
    (rx : (r:K)=(x:K)) :
    S.restrict (base (X-C x))=includeSeries43 (S.x-PowerSeries.C r) := by
  rw [S.restrict_base]
  simp only [map_sub,diskEval_X,diskEval_C,←rx,diskScalar43_integral]

theorem OrdinaryChart.abscissa_ne_constant (P : OrdinaryChart) (r : O) :
    P.finiteDisk.x-PowerSeries.C r≠0 := by
  intro h
  have E := congrArg (PowerSeries.coeff (R:=O) 1) h
  simp [OrdinaryChart.finiteDisk,PowerSeries.coeff_X] at E

theorem BranchChart.abscissa_ne_constant (W : BranchChart) (r : O) :
    W.finiteDisk.x-PowerSeries.C r≠0 := by
  intro h
  have E : W.x=PowerSeries.C r := sub_eq_zero.mp h
  have U := W.equation
  rw [E] at U
  have H : aeval (PowerSeries.C r) (curvePolynomial O)=
      PowerSeries.C ((curvePolynomial O).eval r) := by
    let j : O →ₐ[O] Series := Algebra.ofId O Series
    exact Polynomial.aeval_algHom_apply j r (curvePolynomial O)
  rw [H] at U
  have C := congrArg (PowerSeries.coeff (R:=O) 2) U
  simpa [PowerSeries.coeff_X_pow] using C

#print axioms FiniteDisk43.restrict
#print axioms FiniteDisk43.map_mumford
#print axioms FiniteDisk43.map_point
#print axioms BranchChart.abscissa_ne_constant

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
