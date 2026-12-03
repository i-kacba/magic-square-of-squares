import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

/-! Residues on the rational line in the parameters X-a and 1/X. -/
namespace MagicSquareCenter.MixedAbelGlobalResidue

open scoped LaurentSeries nonZeroDivisors BigOperators Classical
open Polynomial

noncomputable section

variable {K : Type*} [Field K]

abbrev T : K⸨X⸩ := HahnSeries.single (1:ℤ) 1

abbrev scalar (a : K) : K⸨X⸩ := algebraMap K K⸨X⸩ a

abbrev pRat (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

theorem scalar_eq (a : K) : algebraMap K K⸨X⸩ a=HahnSeries.C a := by
  rw [HahnSeries.algebraMap_apply']
  exact HahnSeries.ofPowerSeries_C a

private theorem scalar_C (a : K) : scalar a=HahnSeries.C a := scalar_eq a

/-- The power series embedding as a homomorphism over the chosen scalar action. -/
def psAlg : PowerSeries K →ₐ[K] K⸨X⸩ where
  toRingHom := HahnSeries.ofPowerSeries ℤ K
  commutes' a := (HahnSeries.algebraMap_apply' ℤ a).symm

theorem T_inv : (T:K⸨X⸩)⁻¹=HahnSeries.single (-1:ℤ) 1 := by
  rw [HahnSeries.inv_single,inv_one]

private theorem T_transcendental : Transcendental K (T:K⸨X⸩) := by
  let i : K[X] →ₐ[K] PowerSeries K := Polynomial.coeToPowerSeries.algHom K
  have I (p : K[X]) : i p=(p:PowerSeries K) := by
    change PowerSeries.map (algebraMap K K) (p:PowerSeries K)=_
    simp only [Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
  have E : (aeval (T:K⸨X⸩) : K[X] →ₐ[K] K⸨X⸩)=psAlg.comp i := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    change T=HahnSeries.ofPowerSeries ℤ K (i X)
    rw [I,Polynomial.coe_X]
    exact (HahnSeries.ofPowerSeries_X (Γ:=ℤ) (R:=K)).symm
  rw [transcendental_iff_injective,E]
  change Function.Injective (fun p : K[X] => HahnSeries.ofPowerSeries ℤ K (i p))
  have hi : Function.Injective i := by
    intro p q h
    apply Polynomial.coe_injective K
    simpa only [I] using h
  exact HahnSeries.ofPowerSeries_injective.comp hi

private theorem finite_transcendental (a : K) : Transcendental K (T+scalar a) := by
  have E := (T_transcendental (K:=K)).aeval (X+C a)
    (by simp) (by simp)
  simpa only [map_add,aeval_X,aeval_C] using E

private theorem infinity_transcendental : Transcendental K ((T:K⸨X⸩)⁻¹) :=
  fun H => T_transcendental (IsAlgebraic.inv_iff.mp H)

private def evalRat (x : K⸨X⸩) (hx : Transcendental K x) : RatFunc K →ₐ[K] K⸨X⸩ :=
  IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)

private theorem evalRat_poly (x : K⸨X⸩) (hx : Transcendental K x) (p : K[X]) :
    evalRat x hx (pRat p)=aeval x p := by
  rw [evalRat,IsFractionRing.coe_liftAlgHom,IsFractionRing.lift_algebraMap]
  rfl

/-- At the finite point a the coordinate X is a+T. -/
def finite (a : K) : RatFunc K →ₐ[K] K⸨X⸩ :=
  evalRat (T+scalar a) (finite_transcendental a)

/-- At infinity the coordinate X is T⁻¹. -/
def infinity : RatFunc K →ₐ[K] K⸨X⸩ :=
  evalRat T⁻¹ infinity_transcendental

@[simp] theorem finite_X (a : K) : finite a RatFunc.X=T+scalar a := by
  rw [←RatFunc.algebraMap_X,finite,evalRat_poly,aeval_X]

@[simp] theorem infinity_X : infinity (RatFunc.X : RatFunc K)=(T:K⸨X⸩)⁻¹ := by
  rw [←RatFunc.algebraMap_X,infinity,evalRat_poly,aeval_X]

@[simp] theorem finite_C (a b : K) : finite a (RatFunc.C b)=scalar b := by
  rw [←RatFunc.algebraMap_C,finite,evalRat_poly,aeval_C]

@[simp] theorem infinity_C (b : K) : infinity (RatFunc.C b)=scalar b := by
  rw [←RatFunc.algebraMap_C,infinity,evalRat_poly,aeval_C]

/-- Laurent residue of a coefficient multiplying the differential dT. -/
def residue : K⸨X⸩ →+ K := HahnSeries.coeff.addMonoidHom (-1)

@[simp] theorem residue_apply (f : K⸨X⸩) : residue f=f.coeff (-1) := rfl

def resFinite (a : K) : RatFunc K →+ K :=
  residue.comp (finite a).toAddMonoidHom

/-- Since dX = -T⁻² dT, the residue at infinity is minus the coefficient of T. -/
def resInfinity : RatFunc K →+ K :=
  -(HahnSeries.coeff.addMonoidHom 1).comp (infinity (K:=K)).toAddMonoidHom

@[simp] theorem resFinite_apply (a : K) (f : RatFunc K) :
    resFinite a f=(finite a f).coeff (-1) := rfl

@[simp] theorem resInfinity_apply (f : RatFunc K) :
    resInfinity f= -(infinity f).coeff 1 := rfl

theorem resInfinity_pullback (f : RatFunc K) :
    resInfinity f=residue (HahnSeries.single (-2:ℤ) (-1) * infinity f) := by
  rw [resInfinity_apply,residue_apply,HahnSeries.coeff_single_mul]
  norm_num

abbrev ps (f : PowerSeries K) : K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K f

theorem ps_coeff_neg (f : PowerSeries K) {n : ℤ} (h : n<0) :
    (ps f).coeff n=0 := by
  change (HahnSeries.ofPowerSeries ℤ K f).coeff n=0
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨i,hi⟩
  have E : (i:ℤ)=n := hi
  omega

theorem ps_coeff_zero (f : PowerSeries K) : (ps f).coeff 0=f.constantCoeff := by
  simpa using (HahnSeries.ofPowerSeries_apply_coeff (Γ:=ℤ) f 0)

theorem finite_poly (a : K) (p : K[X]) :
    finite a (pRat p)=ps (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) p) := by
  rw [finite,evalRat_poly]
  let i : PowerSeries K →ₐ[K] K⸨X⸩ := psAlg
  change aeval (T+scalar a) p=i (aeval (PowerSeries.X+PowerSeries.C a) p)
  rw [←Polynomial.aeval_algHom_apply]
  change aeval (T+scalar a) p=aeval (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X+PowerSeries.C a)) p
  rw [map_add,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C,←scalar_eq]

@[simp] theorem resFinite_poly (a : K) (p : K[X]) : resFinite a (pRat p)=0 := by
  rw [resFinite_apply,finite_poly]
  exact ps_coeff_neg _ (by decide)

theorem infinity_poly (p : K[X]) : infinity (pRat p)=aeval (T:K⸨X⸩)⁻¹ p := by
  rw [infinity,evalRat_poly]

private theorem infinity_poly_coeff (p : K[X]) : (infinity (pRat p)).coeff 1=0 := by
  rw [infinity,evalRat_poly]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,HahnSeries.coeff_add,hp,hq,add_zero]
  | monomial n a =>
    rw [aeval_monomial,T_inv,HahnSeries.single_pow,scalar_eq,HahnSeries.C_apply,
      HahnSeries.single_mul_single,HahnSeries.coeff_single]
    have h : (1:ℤ)≠0+n • (-1:ℤ) := by simp; omega
    simp only [one_pow,mul_one,if_neg h]

@[simp] theorem resInfinity_poly (p : K[X]) : resInfinity (pRat p)=0 := by
  simp only [resInfinity_apply,infinity_poly_coeff,neg_zero]

def pole (b : K) : RatFunc K := (RatFunc.X-RatFunc.C b)⁻¹

private theorem ps_unit_inv (f : PowerSeries K) (h : f.constantCoeff≠0) :
    ∃ G : PowerSeries K, (ps f)⁻¹=ps G ∧ f.constantCoeff*G.constantCoeff=1 := by
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  let G : PowerSeries K := ↑u⁻¹
  have E : f*G=1 := by rw [←hu]; exact Units.mul_inv u
  have H := congrArg (HahnSeries.ofPowerSeries ℤ K) E
  rw [map_mul,map_one] at H
  change ps f * ps G=1 at H
  refine ⟨G, ?_, ?_⟩
  · have hn : ps f≠0 := by intro Z; rw [Z,zero_mul] at H; exact zero_ne_one H
    rw [←inv_mul_cancel_left₀ hn (ps G),H,mul_one]
  · simpa only [map_mul,map_one] using congrArg PowerSeries.constantCoeff E

private theorem finite_pole_regular {a b : K} (h : a≠b) :
    ∃ G : PowerSeries K, finite a (pole b)=ps G := by
  let F : PowerSeries K := PowerSeries.X+PowerSeries.C (a-b)
  have f0 : F.constantCoeff≠0 := by simpa [F] using sub_ne_zero.mpr h
  obtain ⟨G,inv,_⟩ := ps_unit_inv F f0
  refine ⟨G,?_⟩
  rw [pole,map_inv₀,map_sub,finite_X,finite_C,←inv]
  congr 1
  simp only [F,map_add,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C,←scalar_eq,map_sub]
  ring

private theorem finite_pole_self (a : K) : finite a (pole a)=T⁻¹ := by
  simp only [pole,map_inv₀,map_sub,finite_X,finite_C,add_sub_cancel_right]

private theorem infinity_pole (a : K) :
    ∃ G : PowerSeries K, infinity (pole a)=T*ps G ∧ G.constantCoeff=1 := by
  let F : PowerSeries K := 1-PowerSeries.C a*PowerSeries.X
  have F0 : F.constantCoeff=1 := by simp [F]
  obtain ⟨G,inv,g0⟩ := ps_unit_inv F (by rw [F0]; exact one_ne_zero)
  refine ⟨G,?_,by simpa only [F0,one_mul] using g0⟩
  rw [pole,map_inv₀,map_sub,infinity_X,infinity_C,←inv]
  have Tn : (T:K⸨X⸩)≠0 := by simp
  have E : (T:K⸨X⸩)⁻¹-scalar a=T⁻¹*ps F := by
    simp only [F,map_sub,map_one,map_mul,HahnSeries.ofPowerSeries_C,HahnSeries.ofPowerSeries_X,←scalar_eq]
    field_simp [Tn]
  rw [E,mul_inv_rev,inv_inv,mul_comm]

theorem finite_pole_residue (a b c : K) (n : ℕ) :
    resFinite a (RatFunc.C c*pole b^(n+1))=if a=b ∧ n=0 then c else 0 := by
  classical
  by_cases H : a=b
  · subst b
    rw [resFinite_apply,map_mul,map_pow,finite_C,finite_pole_self,T_inv,HahnSeries.single_pow,
      scalar_C,HahnSeries.C_apply,HahnSeries.single_mul_single,HahnSeries.coeff_single]
    cases n with
    | zero => simp
    | succ n =>
      have hn : (-1:ℤ)≠0+(n+1+1) • (-1:ℤ) := by
        simp only [zero_add,nsmul_eq_mul,Int.natCast_succ]
        omega
      simp only [one_pow,mul_one,hn,if_false,true_and,Nat.succ_ne_zero]
  · obtain ⟨G,E⟩ := finite_pole_regular H
    rw [resFinite_apply,map_mul,map_pow,finite_C,E]
    have F : scalar c=ps (PowerSeries.C c) := (scalar_eq c).trans (HahnSeries.ofPowerSeries_C c).symm
    rw [F,←map_pow,←map_mul,ps_coeff_neg _ (by decide)]
    simp [H]

theorem infinity_pole_residue (a c : K) (n : ℕ) :
    resInfinity (RatFunc.C c*pole a^(n+1))=if n=0 then -c else 0 := by
  obtain ⟨G,E,G0⟩ := infinity_pole a
  rw [resInfinity_apply,map_mul,map_pow,infinity_C,E,mul_pow,←mul_assoc,scalar_C,HahnSeries.C_apply]
  change -(HahnSeries.single 0 c*(HahnSeries.single (1:ℤ) (1:K))^(n+1)*ps G^(n+1)).coeff 1=_
  rw [HahnSeries.single_pow,HahnSeries.single_mul_single,HahnSeries.coeff_single_mul,←map_pow]
  simp only [one_pow,mul_one,zero_add,nsmul_eq_mul,mul_one]
  cases n with
  | zero =>
    simp [ps_coeff_zero,G0]
  | succ n =>
    rw [ps_coeff_neg _ (by push_cast; omega)]
    simp

#print axioms finite_pole_residue
#print axioms infinity_pole_residue

end
end MagicSquareCenter.MixedAbelGlobalResidue
