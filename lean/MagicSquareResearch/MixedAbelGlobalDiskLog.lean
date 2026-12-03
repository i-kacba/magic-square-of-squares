import MagicSquareResearch.MixedAbelCenteredFunction
import MagicSquareResearch.MixedAbelIdenticalFraction
import MagicSquareResearch.MixedAbelTraceSupportPair

/-! The finite logarithm uses the same seven-adic scalar in the global and
disk fraction-field expansions. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedAbelDiskDivisor MixedAbelPolar MixedAbelTraceSupport
open MixedAbelSpecialization (modelPolynomial)
open MixedAbelIdenticalFraction (ofScalar)
open MixedCantorGeometry (Affine base Y)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluate the pair of rational coefficients at a specified branch. -/
def pairExpansion (e : RatFunc K →ₐ[K] K⸨X⸩) (y : K⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial K))) : FunctionPair K →+* K⸨X⸩ where
  toFun z := e z.re+e z.im*y
  map_zero' := by simp
  map_one' := by
    change e 1+e 0*y=1
    simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_mul,map_add]
    linear_combination -(e z.im*e w.im)*hy

theorem pairExpansion_constant (e : RatFunc K →ₐ[K] K⸨X⸩) (y : K⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial K))) (c : K) :
    pairExpansion e y hy (constantPair c)=MixedAbelGlobalResidue.scalar c := by
  change e (algebraMap K[X] (RatFunc K) (C c))+e 0*y=_
  rw [map_zero,zero_mul,add_zero,RatFunc.algebraMap_C]
  exact e.commutes c

omit [CharZero K] in
theorem pairExpansion_transport (L : K⸨X⸩ →ₐ[K] K⸨X⸩)
    (e : RatFunc K →ₐ[K] K⸨X⸩) (y : K⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial K)))
    (hLy : (L y)^2=(L.comp e) (pRat (modelPolynomial K))) (z : FunctionPair K) :
    L (pairExpansion e y hy z)=pairExpansion (L.comp e) (L y) hLy z := by
  change L (e z.re+e z.im*y)=L (e z.re)+L (e z.im)*L y
  rw [map_add,map_mul]

theorem pairExpansion_function_xy (e : RatFunc K →ₐ[K] K⸨X⸩) (y : K⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial K))) :
    let E := (pairExpansion e y hy).comp (functionToPair K)
    E (algebraMap Affine F (base X))=e RatFunc.X ∧
      E (algebraMap Affine F Y)=y := by
  simp only [RingHom.comp_apply,functionToPair_affine]
  constructor
  · change e (pRat ((X:ℚ[X]).map (Rat.castHom K)))+
      e (pRat ((0:ℚ[X]).map (Rat.castHom K)))*y=e RatFunc.X
    simp only [Polynomial.map_X,Polynomial.map_zero,map_zero,zero_mul,add_zero,RatFunc.algebraMap_X]
  · change e (pRat ((0:ℚ[X]).map (Rat.castHom K)))+
      e (pRat ((1:ℚ[X]).map (Rat.castHom K)))*y=y
    simp only [Polynomial.map_zero,Polynomial.map_one,map_zero,map_one,one_mul,zero_add]

/-- Two field expansions agree on every rational function as soon as they
agree on the two affine coordinates. -/
theorem expansions_eq_of_xy {E H : F →+* K⸨X⸩}
    (hx : E (algebraMap Affine F (base X))=H (algebraMap Affine F (base X)))
    (hy : E (algebraMap Affine F Y)=H (algebraMap Affine F Y)) : E=H := by
  let i := algebraMap Affine F
  have P : (E.comp i).comp base=(H.comp i).comp base := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · exact hx
  apply IsFractionRing.ringHom_ext (A:=Affine)
  intro p
  have D : p=base p.re+base p.im*Y := by
    rcases p with ⟨r,s⟩
    simpa only [base,Y,Algebra.smul_def] using
      (QuadraticAlgebra.mk_eq_add_smul_omega (a:=MixedCantorLog.curve) (b:=0) r s)
  rw [D]
  simp only [map_add,map_mul,hy]
  exact congrArg₂ (fun x y => x+y*H (i Y))
    (RingHom.congr_fun P p.re) (RingHom.congr_fun P p.im)

/-- Comparison of finite logarithms in a compositum chart, with the
normalizing scalar in the field of the rational coefficients. -/
theorem logApprox_expansion (e : RatFunc K →ₐ[K] K⸨X⸩) (y : K⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial K))) (D : F →+* K⸨X⸩)
    (hx : D (algebraMap Affine F (base X))=e RatFunc.X)
    (hY : D (algebraMap Affine F Y)=y)
    (f : F) (c : Kˣ) (N : ℕ) :
    pairExpansion e y hy (logApprox f c N)=
      aeval (D f/MixedAbelGlobalResidue.scalar (c:K)-1) (MixedAbelBoundary.logPartial N) := by
  let E := pairExpansion e y hy
  obtain ⟨h₁,h₂⟩ := pairExpansion_function_xy e y hy
  have P : E.comp (functionToPair K)=D := expansions_eq_of_xy (h₁.trans hx.symm) (h₂.trans hY.symm)
  have f_eq : E (functionToPair K f)=D f := RingHom.congr_fun P f
  have C_eq : E.comp (constantPair.comp (Rat.castHom K))=algebraMap ℚ K⸨X⸩ :=
    RingHom.ext_rat _ _
  have invc : E (constantPair ((c:K)⁻¹))=(MixedAbelGlobalResidue.scalar (c:K))⁻¹ := by
    change pairExpansion e y hy (constantPair ((c:K)⁻¹))=_
    rw [pairExpansion_constant]
    exact map_inv₀ (algebraMap K K⸨X⸩) _
  change E (logApprox f c N)=_
  rw [logApprox,hom_eval₂,C_eq,map_sub,map_mul,map_one,f_eq,invc,←div_eq_mul_inv,aeval_def]

theorem localExpansion_scalar (q : O) (hq : ‖q‖<1) (c : Q₇) :
    localExpansion q hq (ofScalar c)=MixedAbelGlobalResidue.scalar c := by
  have E : (localExpansion q hq).comp ofScalar=algebraMap Q₇ Q₇⸨X⸩ := by
    apply IsFractionRing.ringHom_ext (A:=O)
    intro a
    change localExpansion q hq (frac (MixedAbelDiskDivisor.scalar (a:Q₇)))=
      MixedAbelGlobalResidue.scalar (a:Q₇)
    rw [scalar_integral,localExpansion_disk,centeredSeries_apply,
      show MixedAbelDiskPole.shift q hq (PowerSeries.C a)=PowerSeries.C a from
        (MixedAbelDiskPole.shift q hq).commutes a,PowerSeries.map_C]
    exact psAlg.commutes _
  exact RingHom.congr_fun E c

local instance : Algebra ℚ FunctionField := (ofScalar.comp (Rat.castHom Q₇)).toAlgebra

/-- The actual disk expansion has the same finite logarithm as the global
pair evaluated after the coordinate substitution. This applies to every
order and every seven-adic unit used for normalization. -/
theorem localExpansion_logApprox (e : RatFunc Q₇ →ₐ[Q₇] Q₇⸨X⸩) (y : Q₇⸨X⸩)
    (hy : y^2=e (pRat (modelPolynomial Q₇))) (r : F →+* FunctionField)
    (q : O) (hq : ‖q‖<1)
    (hx : localExpansion q hq (r (algebraMap Affine F (base X)))=e RatFunc.X)
    (hY : localExpansion q hq (r (algebraMap Affine F Y))=y)
    (f : F) (c : Q₇ˣ) (N : ℕ) :
    pairExpansion e y hy (logApprox f c N)=
      localExpansion q hq
        (aeval (r f/ofScalar (c:Q₇)-1) (MixedAbelBoundary.logPartial N)) := by
  let l := localExpansion q hq
  have C_eq : l.comp (algebraMap ℚ FunctionField)=algebraMap ℚ Q₇⸨X⸩ :=
    RingHom.ext_rat _ _
  have S : l (ofScalar (c:Q₇))=MixedAbelGlobalResidue.scalar (c:Q₇) := localExpansion_scalar q hq c
  have E := logApprox_expansion e y hy (l.comp r) hx hY f c N
  exact E.trans (by
    change _ = l _
    simp only [aeval_def]
    rw [hom_eval₂,C_eq,map_sub,map_div₀,map_one,S] <;> rfl)

#print axioms pairExpansion_transport
#print axioms pairExpansion_function_xy
#print axioms expansions_eq_of_xy
#print axioms logApprox_expansion
#print axioms localExpansion_scalar
#print axioms localExpansion_logApprox

end
end MagicSquareCenter.MixedAbelGlobalDisk
