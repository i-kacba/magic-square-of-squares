import MagicSquareResearch.Edge01SelmerImage
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Finiteness of number-field square classes of bounded odd prime support. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil.Weak

open IsDedekindDomain NumberField FractionalIdeal Edge01SelmerImage
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped NumberField nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "FI" => FractionalIdeal R⁰ K
local notation "Pr" => HeightOneSpectrum R
local notation "princ" => toPrincipalIdeal R K

/-- Clear a square denominator, preserving the square class. -/
theorem integral_rep (c : SquareClasses K) :
    ∃ r : R, ∃ h : algebraMap R K r ≠ 0, squareClass (algebraMap R K r) h=c := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α:=Kˣ) 2).range c
  obtain ⟨a,b,hb,E⟩ := IsFractionRing.div_surjective R (x:K)
  have bn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K:=K) hb
  have eq : algebraMap R K (a*b)=(x:K)*(algebraMap R K b)^2 := by
    rw [←E,map_mul]; field_simp [bn]
  have rn := eq ▸ mul_ne_zero x.ne_zero (pow_ne_zero 2 bn)
  refine ⟨a*b,rn,QuotientGroup.eq_iff_div_mem.mpr ⟨Units.mk0 _ bn,?_⟩⟩
  apply Units.ext
  simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_div_eq_div_val]
  change (algebraMap R K b)^2=algebraMap R K (a*b)/(x:K)
  rw [eq]; field_simp

def idealFrom (e : Pr → ℤ) : FIˣ :=
  Units.mk0 (∏ᶠ v : Pr, (v.asIdeal : FI) ^ e v)
    (finprod_ne_zero fun v => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

def halfIdeal (I : FIˣ) : FIˣ := idealFrom (fun v => count K v I / 2)
def parityIdeal (I : FIˣ) : FIˣ := idealFrom (fun v => count K v I % 2)

theorem split_ideal (I : FIˣ) : I=(halfIdeal I)^2*parityIdeal I := by
  classical
  apply Units.ext
  -- The factorization is determined prime by prime.
  refine (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm.trans
    (Eq.trans ?_ (finprod_heightOneSpectrum_factorization' K ((halfIdeal I)^2*parityIdeal I).ne_zero))
  apply finprod_congr
  intro v
  congr 1
  have base := finite_factors (I:FI)
  have half : ∀ᶠ v : Pr in Filter.cofinite, count K v I / 2=0 :=
    base.mono (by intro v h; rw [h]; decide)
  have parity : ∀ᶠ v : Pr in Filter.cofinite, count K v I % 2=0 :=
    base.mono (by intro v h; rw [h]; decide)
  change count K v I=count K v (↑((halfIdeal I)^2)*↑(parityIdeal I))
  rw [count_mul K v ((halfIdeal I)^2).ne_zero (parityIdeal I).ne_zero,Units.val_pow_eq_pow_val,count_pow]
  change count K v I=2*count K v (∏ᶠ v : Pr, (v.asIdeal : FI)^(count K v I/2))+
    count K v (∏ᶠ v : Pr, (v.asIdeal : FI)^(count K v I%2))
  rw [count_finprod K _ _ half,count_finprod K _ _ parity]
  omega

/-- A field unit with trivial principal fractional ideal comes from an integer unit. -/
theorem principal_one {x : Kˣ} (H : princ x=1) :
    ∃ e : Rˣ, Units.map (algebraMap R K).toMonoidHom e=x := by
  have integral (y : Kˣ) (h : princ y=1) : ∃ t : R, algebraMap R K t=(y:K) := by
    have mem := mem_spanSingleton_self R⁰ (y:K)
    have eq := congrArg Units.val h
    rw [coe_toPrincipalIdeal,Units.val_one] at eq
    exact (mem_one_iff R⁰).mp (eq ▸ mem)
  obtain ⟨a,ha⟩ := integral x H
  obtain ⟨b,hb⟩ := integral x⁻¹ (by rw [map_inv,H,inv_one])
  have ab : a*b=1 := by
    apply (FaithfulSMul.algebraMap_injective R K)
    rw [map_mul,ha,hb,map_one]; simp
  exact ⟨⟨a,b,ab,(mul_comm _ _).trans ab⟩,Units.ext ha⟩

def unitSquareClass : SquareClasses R →* SquareClasses K :=
  QuotientGroup.map _ _ (Units.map (algebraMap R K).toMonoidHom)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,(map_pow _ x 2).symm⟩)

theorem finite_unit_classes : Finite (SquareClasses R) := by
  let _ : Group.FG Rˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  let _ := Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ (n:=2) (by decide)
  infer_instance

end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil.Weak
