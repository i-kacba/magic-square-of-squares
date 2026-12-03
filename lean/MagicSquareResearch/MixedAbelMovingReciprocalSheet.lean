import MagicSquareResearch.MixedAbelMovingReciprocalChart
import MagicSquareResearch.MixedAbelGlobalDiskFinite
import MagicSquareResearch.MixedAbelGlobalDiskFunction

/-! The global finite sheet selected by the rational ordinate. -/
namespace MagicSquareCenter.MixedAbelMovingReciprocal
open MixedAbelGlobalDisk MixedAbelGlobalResidue MixedAbelDiskDivisor
open MixedAbelRelation (differential)
open MixedAbelSpecialization (modelPolynomial)
open MixedCantorGeometry (Affine base Y)
open Polynomial hiding factor
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine
variable {K : Type*} [Field K] [CharZero K] [Algebra Q₇ K]
local notation "Xₚ" => (PowerSeries.X : K⟦X⟧)

def chart {a b : O} {v W : O⟦X⟧} (form : differential false a b v W) : InfinityChart :=
  ⟨v,form.1,form.2.1⟩

theorem moving_sheet_exists {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W) :
    ∃ B : K⟦X⟧, B.constantCoeff=(y:K) ∧ (ps B)^2=finite (x:K) (pRat (modelPolynomial K)) := by
  let q := movingParameter curve hx
  obtain ⟨X',Y',_,_,_,xc,yc,yn,_,E,_⟩ := moving_coordinates (K:=K) curve hx a b v W form q (moving_small curve hx) rfl
  apply exists_chart_at_ordinate _ yn
  simpa only [map_pow,constant_aeval,xc,yc] using congrArg PowerSeries.constantCoeff E

theorem moving_sheet {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3)
    (B : K⟦X⟧) (yc : B.constantCoeff=(y:K)) (H : (ps B)^2=finite (x:K) (pRat (modelPolynomial K))) :
    let S := chart form
    let D := localInfinityExpansion (K:=K) S q hq
    ∃ (e : RatFunc K →ₐ[K] K⸨X⸩) (z : K⸨X⸩), z^2=e (pRat (modelPolynomial K)) ∧
      D (algebraMap Affine F (base X))=e RatFunc.X ∧ D (algebraMap Affine F Y)=z ∧
      ∀ r₀ r₁ : RatFunc K, residue ((e r₀+e r₁*z)*ps (shifted (K:=K) q hq W))=
        residue (sheet (finite (x:K) r₀) (finite (x:K) r₁)
          (finite (x:K) (RatFunc.C (integralMap a)+RatFunc.C (integralMap b)*RatFunc.X)) (ps B)) := by
  obtain ⟨X',Y',u,U,Z,_,YC,yn,P,E,D⟩ := moving_coordinates (K:=K) curve hx a b v W form q hq eq
  let s := Xₚ*(u:K⟦X⟧)
  let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
  let e := L.comp (finite (x:K))
  have R := unramified_disk_residue (modelPolynomial K) (x:K) (y:K) (integralMap a) (integralMap b)
    X' Y' (shifted q hq W) B yn YC yc E H u P D
  obtain ⟨Xeq,Yeq,_⟩ := R 0 0
  have yz : (ps Y')^2=e (pRat (modelPolynomial K)) := by
    change (ps Y')^2=L (finite (x:K) _)
    change L (ps B)=ps Y' at Yeq
    rw [←Yeq,←map_pow,H]
  obtain ⟨A,C⟩ := localInfinityExpansion_xy (K:=K) (chart form) q hq
  let V := ps (shifted (K:=K) q hq v)
  have Vx : V*ps X'=1 := by simpa only [map_mul,map_one] using congrArg ps U
  have vn : V≠0 := by intro V0; rw [V0,zero_mul] at Vx; exact zero_ne_one Vx
  have iv : V⁻¹=ps X' := by rw [←one_div,eq_comm,eq_div_iff vn,mul_comm,Vx]
  refine ⟨e,ps Y',yz,?_,?_,fun r₀ r₁ => (R r₀ r₁).2.2⟩
  · exact A.trans (iv.trans Xeq.symm)
  · rw [C,Z]
    change _ / V^3=psAlg (_*X'^3)
    rw [map_mul,map_pow,div_eq_mul_inv,←inv_pow,iv]
    rfl

#print axioms moving_sheet_exists
#print axioms moving_sheet
end
end MagicSquareCenter.MixedAbelMovingReciprocal
