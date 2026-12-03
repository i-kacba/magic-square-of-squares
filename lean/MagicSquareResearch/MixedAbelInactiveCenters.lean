import MagicSquareResearch.MixedAbelTraceSupportPair
import MagicSquareResearch.MixedAbelGlobalDiskCoordinates

/-! Regularity conditions on both rational coefficients of a curve function. -/
namespace MagicSquareCenter.MixedAbelInactiveCenters

open Polynomial MixedAbelGlobalResidue MixedAbelTraceSupport
open MixedAbelSpecialization (modelPolynomial)
open MixedCantorGeometry (Affine)
open scoped LaurentSeries PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "L" => K⸨X⸩
local notation "S" => PowerSeries K

/-- In a chosen Laurent coordinate, the imaginary coefficient is divisible
by `t` in the power-series lattice. The equation for `y²` makes this a subring
when its product with `t²` is a power series. -/
def regularPairs (e : RatFunc K →ₐ[K] L) (t : L) (g : S)
    (hg : e (pRat (modelPolynomial K))*t^2=ps g) : Subring (FunctionPair K) where
  carrier := {z | ∃ a b : S, e z.re=ps a ∧ e z.im=t*ps b}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  one_mem' := ⟨1,0,by simp [QuadraticAlgebra.re_one],by simp [QuadraticAlgebra.im_one]⟩
  add_mem' := by
    rintro z w ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    refine ⟨a+c,b+d,?_,?_⟩
    · simp only [QuadraticAlgebra.re_add,map_add,ha,hc]
    · simp only [QuadraticAlgebra.im_add,map_add,hb,hd,mul_add]
  mul_mem' := by
    rintro z w ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    refine ⟨a*c+g*b*d,a*d+b*c,?_,?_⟩
    · simp only [QuadraticAlgebra.re_mul,map_add,map_mul,ha,hc,hb,hd]
      linear_combination (ps b*ps d)*hg
    · simp only [QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,map_mul,ha,hc,hb,hd]
      ring
  neg_mem' := by
    rintro z ⟨a,b,ha,hb⟩
    exact ⟨-a,-b,by simpa only [QuadraticAlgebra.re_neg,map_neg] using congrArg Neg.neg ha,
      by simpa only [QuadraticAlgebra.im_neg,map_neg,mul_neg] using congrArg Neg.neg hb⟩

omit [CharZero K] in
private theorem constant_regular (e : RatFunc K →ₐ[K] L) (t : L) (g : S)
    (hg : e (pRat (modelPolynomial K))*t^2=ps g) (c : K) :
    constantPair c∈regularPairs e t g hg := by
  refine ⟨PowerSeries.C c,0,?_,?_⟩
  · change e (RatFunc.C c)=_
    exact (e.commutes c).trans (psAlg.commutes c).symm
  · change e 0=t*ps 0
    simp

theorem log_regular (e : RatFunc K →ₐ[K] L) (t : L) (g : S)
    (hg : e (pRat (modelPolynomial K))*t^2=ps g) {f : FractionRing Affine}
    (hf : functionToPair K f∈regularPairs e t g hg) (c : Kˣ) (N : ℕ) :
    logApprox f c N∈regularPairs e t g hg := by
  let R := regularPairs e t g hg
  have E : functionToPair K f*constantPair ((c:K)⁻¹)-1∈R :=
    R.sub_mem (R.mul_mem hf (constant_regular e t g hg _)) R.one_mem
  unfold logApprox
  generalize MixedAbelBoundary.logPartial N = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact R.add_mem hp hq
  | monomial n a =>
    rw [eval₂_monomial]
    exact R.mul_mem (constant_regular e t g hg _) (R.pow_mem E n)

omit [CharZero K] in
theorem ps_mul (a b : S) : ps (a*b)=ps a*ps b :=
  (HahnSeries.ofPowerSeries ℤ K).map_mul _ _

omit [CharZero K] in
theorem ps_add (a b : S) : ps (a+b)=ps a+ps b :=
  (HahnSeries.ofPowerSeries ℤ K).map_add _ _

omit [CharZero K] in
theorem ps_neg (a : S) : ps (-a)=-ps a :=
  (HahnSeries.ofPowerSeries ℤ K).map_neg _

omit [CharZero K] in
theorem ps_ne_of_constant {b : S} (bn : b.constantCoeff≠0) : ps b≠0 := by
  intro E
  exact bn ((ps_coeff_zero b).symm.trans (by rw [E,HahnSeries.coeff_zero]))

omit [CharZero K] in
theorem ps_inverse (b : S) (bn : b.constantCoeff≠0) :
    ∃ B : S, (ps b)⁻¹=ps B := by
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr bn)
  refine ⟨↑u⁻¹,?_⟩
  apply mul_right_cancel₀ (ps_ne_of_constant bn)
  rw [inv_mul_cancel₀ (ps_ne_of_constant bn),←map_mul,←hu,Units.inv_mul,map_one]

/-- A cleared denominator in the base-polynomial direction gives explicit
rational representatives for both coefficients of the same function. -/
theorem pair_coords_of_mul {f : FractionRing Affine} {p : ℚ[X]} {z : Affine}
    (pn : p≠0)
    (h : f*algebraMap Affine (FractionRing Affine) (MixedCantorGeometry.base p)=
      algebraMap Affine (FractionRing Affine) z) :
    (functionToPair K f).re = pRat (z.re.map (Rat.castHom K))/pRat (p.map (Rat.castHom K)) ∧
    (functionToPair K f).im = pRat (z.im.map (Rat.castHom K))/pRat (p.map (Rat.castHom K)) := by
  have E := congrArg (functionToPair K) h
  simp only [map_mul,functionToPair_affine,affineToModel_base,coordToPair_base] at E
  have nz : pRat (p.map (Rat.castHom K))≠0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero pn)
  constructor <;> apply (eq_div_iff nz).mpr
  · have R := congrArg QuadraticAlgebra.re E
    simpa [QuadraticAlgebra.re_mul,coordToPair,affineToModel] using R
  · have I := congrArg QuadraticAlgebra.im E
    simpa [QuadraticAlgebra.im_mul,coordToPair,affineToModel] using I

#print axioms log_regular
#print axioms pair_coords_of_mul

end
end MagicSquareCenter.MixedAbelInactiveCenters

