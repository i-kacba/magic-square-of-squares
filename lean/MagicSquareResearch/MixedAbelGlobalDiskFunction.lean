import MagicSquareResearch.MixedAbelGlobalResidue
import MagicSquareResearch.MixedAbelGlobalDiskShift
import MagicSquareResearch.MixedAbelCenteredFunction
import MagicSquareResearch.MixedAbelIdenticalFractionInfinity

/-! Agreement with the fraction-field expansion used in the polar calculation. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedAbelDiskDivisor MixedAbelPolar
open MixedAbelIdenticalFraction (reciprocalFunction reciprocalFunction_apply)
open MixedCantorGeometry (Affine base Y)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine

variable {K : Type*} [Field K] [Algebra Q₇ K]

def extendLaurent : Q₇⸨X⸩ →+* K⸨X⸩ where
  toFun f := f.map (algebraMap Q₇ K)
  map_zero' := HahnSeries.map_zero (algebraMap Q₇ K).toZeroHom
  map_one' := HahnSeries.map_one (algebraMap Q₇ K).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap Q₇ K).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap Q₇ K).toNonUnitalRingHom

@[simp] theorem extendLaurent_self (f : Q₇⸨X⸩) : extendLaurent (K:=Q₇) f=f := by
  ext i
  change algebraMap Q₇ Q₇ (f.coeff i)=f.coeff i
  simp

theorem extended_residue (f : Q₇⸨X⸩) :
    residue (extendLaurent (K:=K) f)=algebraMap Q₇ K (residue f) := rfl

theorem extended_ps (f : Q₇⟦X⟧) :
    extendLaurent (K:=K) (ps f)=ps (f.map (algebraMap Q₇ K)) := by
  ext i
  cases i with
  | ofNat i =>
    change algebraMap Q₇ K ((HahnSeries.ofPowerSeries ℤ Q₇ f).coeff (i:ℤ)) =
      (HahnSeries.ofPowerSeries ℤ K (f.map (algebraMap Q₇ K))).coeff (i:ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
  | negSucc i =>
    change algebraMap Q₇ K ((ps f).coeff (Int.negSucc i)) = (ps (f.map _)).coeff (Int.negSucc i)
    rw [ps_coeff_neg _ (Int.negSucc_lt_zero i),ps_coeff_neg _ (Int.negSucc_lt_zero i),map_zero]

theorem localExpansion_integral (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) :
    extendLaurent (K:=K) (localExpansion q hq (frac (includeSeries f)))=ps (shifted q hq f) := by
  rw [localExpansion_disk,centeredSeries_apply,extended_ps]
  change ps (((MixedAbelDiskPole.shift q hq f).map PadicInt.Coe.ringHom).map (algebraMap Q₇ K))=_
  rfl

def localFiniteExpansion (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+PowerSeries.X ∨ S.y=PowerSeries.C c+PowerSeries.X)
    (q : O) (hq : ‖q‖<1) : F →+* K⸨X⸩ :=
  extendLaurent.comp ((localExpansion q hq).comp (restrictFunction S param))

/-- The actual disk fraction-field expansion sends the affine generators
to the shifted power series of the restriction chart. -/
theorem localFiniteExpansion_xy (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+PowerSeries.X ∨ S.y=PowerSeries.C c+PowerSeries.X)
    (q : O) (hq : ‖q‖<1) :
    let E := localFiniteExpansion (K:=K) S param q hq
    E (algebraMap Affine F (base X))=ps (shifted q hq S.x) ∧
      E (algebraMap Affine F Y)=ps (shifted q hq S.y) := by
  dsimp only [localFiniteExpansion,RingHom.comp_apply]
  rw [restrictFunction_apply,restrictFunction_apply,restrictFinite_base,restrictFinite_Y]
  have hx : evalIn S.x X=includeSeries S.x := eval₂_X _ _
  rw [hx]
  exact ⟨localExpansion_integral q hq _,localExpansion_integral q hq _⟩

def localInfinityExpansion (S : InfinityChart) (q : O) (hq : ‖q‖<1) : F →+* K⸨X⸩ :=
  extendLaurent.comp ((localExpansion q hq).comp (reciprocalFunction S))

/-- The Laurent series of the actual reciprocal restriction are 1/v and
w/v³, where v and w are centered in the same disk parameter. -/
theorem localInfinityExpansion_xy (S : InfinityChart) (q : O) (hq : ‖q‖<1) :
    let E := localInfinityExpansion (K:=K) S q hq
    let v := ps (shifted q hq S.v)
    let w := ps (shifted q hq PowerSeries.X)
    E (algebraMap Affine F (base X))=v⁻¹ ∧ E (algebraMap Affine F Y)=w/v^3 := by
  let L : Punctured →+* K⸨X⸩ :=
    extendLaurent.comp ((localExpansion q hq).comp puncturedFunction)
  have V (z : Series) : L (psIn z)=ps (shifted q hq z) := by
    change extendLaurent (localExpansion q hq (puncturedFunction (puncture (includeSeries z))))=_
    rw [punctured_function_include]
    exact localExpansion_integral q hq z
  have E := congrArg L (vx S)
  rw [map_mul,map_one,V] at E
  have vn : ps (shifted (K:=K) q hq S.v)≠0 := by
    intro Z
    rw [Z,zero_mul] at E
    exact zero_ne_one E
  have hx : L (xInfinity S)=(ps (shifted q hq S.v))⁻¹ := by
    rw [←one_div,eq_div_iff vn,mul_comm,E]
  have hy : L (yInfinity S)=
      ps (shifted q hq PowerSeries.X)/(ps (shifted q hq S.v))^3 := by
    rw [yInfinity,map_mul,map_pow,V,hx,div_eq_mul_inv,inv_pow]
  have A : restrictInfinity S (base X)=xInfinity S := by
    change (evalInfinity S X)*1+(evalInfinity S 0)*yInfinity S=_
    rw [mul_one,map_zero,zero_mul,add_zero]
    exact eval₂_X _ _
  have B : restrictInfinity S Y=yInfinity S := by
    change (evalInfinity S 0)*1+(evalInfinity S 1)*yInfinity S=_
    rw [map_zero,map_one,zero_mul,zero_add,one_mul]
  dsimp only [localInfinityExpansion,RingHom.comp_apply]
  rw [reciprocalFunction_apply,reciprocalFunction_apply,A,B]
  exact ⟨hx,hy⟩

theorem finite_expansion_xy (S : FiniteChart)
    (param : ∃ c : O, S.x=PowerSeries.C c+PowerSeries.X ∨ S.y=PowerSeries.C c+PowerSeries.X)
    (q : O) (hq : ‖q‖<1) :
    let E := (localExpansion q hq).comp (restrictFunction S param)
    E (algebraMap Affine F (base X))=ps (shifted (K:=Q₇) q hq S.x) ∧
      E (algebraMap Affine F Y)=ps (shifted (K:=Q₇) q hq S.y) := by
  simpa only [localFiniteExpansion,RingHom.comp_apply,extendLaurent_self] using
    (localFiniteExpansion_xy (K:=Q₇) S param q hq)

theorem infinity_expansion_xy (S : InfinityChart) (q : O) (hq : ‖q‖<1) :
    let E := (localExpansion q hq).comp (reciprocalFunction S)
    let v := ps (shifted (K:=Q₇) q hq S.v)
    let w := ps (shifted (K:=Q₇) q hq PowerSeries.X)
    E (algebraMap Affine F (base X))=v⁻¹ ∧ E (algebraMap Affine F Y)=w/v^3 := by
  simpa only [localInfinityExpansion,RingHom.comp_apply,extendLaurent_self] using
    (localInfinityExpansion_xy (K:=Q₇) S q hq)

#print axioms extended_residue
#print axioms localFiniteExpansion_xy
#print axioms localInfinityExpansion_xy

end
end MagicSquareCenter.MixedAbelGlobalDisk
