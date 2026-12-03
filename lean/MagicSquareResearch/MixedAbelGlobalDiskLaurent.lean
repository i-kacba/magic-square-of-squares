import MagicSquareResearch.MixedAbelGlobalDiskCoordinates

/-! Changing coordinates on the Laurent field transports a complete
meromorphic differential, including arbitrary finite pole order. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue
open scoped PowerSeries LaurentSeries BigOperators Classical

noncomputable section

variable {K : Type*} [Field K]
local notation "Xₚ" => (PowerSeries.X : K⟦X⟧)

theorem subAt_injective {s : K⟦X⟧} (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) :
    Function.Injective (subAt s s0) := by
  let U := isUnit_iff_ne_zero.mpr s1
  let v := s.substInvOfIsUnit U
  have v0 : v.constantCoeff=0 := PowerSeries.constantCoeff_substInvOfIsUnit s U
  have L (f : K⟦X⟧) : subAt v v0 (subAt s s0 f)=f := by
    rw [subAt_eq,subAt_eq,
      PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero s0) (.of_constantCoeff_zero v0),
      s.subst_substInvOfIsUnit_right s0 U,←PowerSeries.map_algebraMap_eq_subst_X]
    simp
  exact Function.LeftInverse.injective L

private def laurentSubstRing (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) :
    K⸨X⸩ →+* K⸨X⸩ :=
  IsFractionRing.lift (g:=(HahnSeries.ofPowerSeries ℤ K).comp (subAt s s0).toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp (subAt_injective s0 s1))

def laurentSubst (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) :
    K⸨X⸩ →ₐ[K] K⸨X⸩ where
  toRingHom := laurentSubstRing s s0 s1
  commutes' a := by
    change laurentSubstRing s s0 s1 (scalar a)=scalar a
    have E : scalar a=ps (PowerSeries.C a) :=
      (scalar_eq a).trans (HahnSeries.ofPowerSeries_C a).symm
    rw [E]
    change laurentSubstRing s s0 s1 (algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.C a))=ps (PowerSeries.C a)
    rw [laurentSubstRing,IsFractionRing.lift_algebraMap]
    change ps (subAt s s0 (PowerSeries.C a))=_
    rw [subAt_C]

theorem laurentSubst_ps (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) (f : K⟦X⟧) :
    laurentSubst s s0 s1 (ps f)=ps (subAt s s0 f) := by
  change laurentSubstRing s s0 s1 (algebraMap K⟦X⟧ K⸨X⸩ f)=_
  rw [laurentSubstRing,IsFractionRing.lift_algebraMap]
  rfl

theorem laurentSubst_T (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) :
    laurentSubst s s0 s1 (T:K⸨X⸩)=ps s := by
  rw [show (T:K⸨X⸩)=ps Xₚ from (HahnSeries.ofPowerSeries_X (Γ:=ℤ) (R:=K)).symm,
    laurentSubst_ps,subAt_X]

private theorem single_eq_scalar_mul (n : ℤ) (c : K) :
    HahnSeries.single n c=scalar c*(T:K⸨X⸩)^n := by
  change HahnSeries.single n c=algebraMap K K⸨X⸩ c*(HahnSeries.single 1 1)^n
  rw [scalar_eq,←RatFunc.single_zpow,HahnSeries.C_apply,HahnSeries.single_mul_single,zero_add,mul_one]

private theorem ps_inv_unit (u : K⟦X⟧ˣ) : ps (↑u⁻¹:K⟦X⟧)=(ps (u:K⟦X⟧))⁻¹ := by
  let v := Units.map (HahnSeries.ofPowerSeries ℤ K).toMonoidHom u
  change (↑v⁻¹:K⸨X⸩)=(↑v:K⸨X⸩)⁻¹
  exact Units.val_inv_eq_inv_val v

/-- A Laurent series has a regular remainder and a finite principal part. -/
theorem finite_expansion (f : K⸨X⸩) :
    ∃ (reg : K⟦X⟧) (c : ℕ → K) (N : ℕ),
      f=ps reg+∑ d ∈ Finset.range N, HahnSeries.single (-((d:ℤ)+1)) (c d) := by
  let reg := PowerSeries.mk (fun n => f.coeff n)
  let c (d : ℕ) := f.coeff (-((d:ℤ)+1))
  let N := (-f.order).toNat
  refine ⟨reg,c,N,?_⟩
  ext i
  rw [HahnSeries.coeff_add]
  have E : (∑ d ∈ Finset.range N, HahnSeries.single (-((d:ℤ)+1)) (c d)).coeff i=
      ∑ d ∈ Finset.range N, (HahnSeries.single (-((d:ℤ)+1)) (c d)).coeff i :=
    map_sum (HahnSeries.coeff.addMonoidHom i) _ _
  rw [E]
  cases i with
  | ofNat n =>
    change f.coeff (n:ℤ)=(HahnSeries.ofPowerSeries ℤ K reg).coeff (n:ℤ)+_
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    have R : reg.coeff n=f.coeff (n:ℤ) := PowerSeries.coeff_mk _ _
    have Z (d : ℕ) : (HahnSeries.single (-((d:ℤ)+1)) (c d)).coeff (Int.ofNat n)=0 :=
      HahnSeries.coeff_single_of_ne (show (n:ℤ)≠-((d:ℤ)+1) by omega)
    rw [R,Finset.sum_eq_zero (fun d _ => Z d),add_zero]
  | negSucc n =>
    change f.coeff (-((n:ℤ)+1))=(ps reg).coeff (-((n:ℤ)+1))+_
    rw [ps_coeff_neg _ (by omega),zero_add]
    by_cases H : n<N
    · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr H)]
      · exact (HahnSeries.coeff_single_same _ _).symm
      · intro d _ ne
        exact HahnSeries.coeff_single_of_ne (by omega)
    · rw [Finset.sum_eq_zero]
      · apply HahnSeries.coeff_eq_zero_of_lt_order
        dsimp only [N] at H
        omega
      · intro d hd
        have J := Finset.mem_range.mp hd
        exact HahnSeries.coeff_single_of_ne (by omega)

variable [CharZero K]

omit [CharZero K] in
private theorem monomial_pull (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0)
    (u : K⟦X⟧ˣ) (hu : s=Xₚ*(u:K⟦X⟧)) (d : ℕ) (c : K) :
    laurentSubst s s0 s1 (HahnSeries.single (-((d:ℤ)+1)) c)*ps (PowerSeries.derivative K s)=
      HahnSeries.single (-((d:ℤ)+1)) c*ps (MixedAbelResidueParameter.pulled u d) := by
  rw [single_eq_scalar_mul,map_mul,map_zpow₀,show laurentSubst s s0 s1 (scalar c)=scalar c from
    (laurentSubst s s0 s1).commutes c,laurentSubst_T]
  have hs : ps s=(T:K⸨X⸩)*ps (u:K⟦X⟧) := by
    rw [hu]
    change HahnSeries.ofPowerSeries ℤ K (Xₚ*(u:K⟦X⟧))=_
    rw [map_mul,HahnSeries.ofPowerSeries_X]
  have D : PowerSeries.derivative K s=(u:K⟦X⟧)+Xₚ*PowerSeries.derivative K u := by
    rw [hu,Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,smul_eq_mul]
    ring
  have P : ps (↑u⁻¹:K⟦X⟧)^(d+1)=(ps (u:K⟦X⟧))^(-((d:ℤ)+1)) := by
    rw [ps_inv_unit,show ((d:ℤ)+1)=((d+1:ℕ):ℤ) by exact_mod_cast rfl,zpow_neg,zpow_natCast,inv_pow]
  rw [hs,mul_zpow,D]
  change _ = _ * (HahnSeries.ofPowerSeries ℤ K
    ((↑u⁻¹:K⟦X⟧)^(d+1)*((u:K⟦X⟧)+Xₚ*PowerSeries.derivative K u)))
  rw [map_mul,map_pow]
  change _ = _ * (ps (↑u⁻¹:K⟦X⟧)^(d+1)*ps ((u:K⟦X⟧)+Xₚ*PowerSeries.derivative K u))
  rw [P]
  ring

/-- The residue of the derivative-weighted Laurent pullback equals the
original residue. No bound on a pole order is imposed. -/
theorem residue_transport (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0) (f : K⸨X⸩) :
    residue (laurentSubst s s0 s1 f*ps (PowerSeries.derivative K s))=residue f := by
  obtain ⟨u,eu⟩ := parameter_unit s0 s1
  obtain ⟨g,c,N,F⟩ := finite_expansion f
  have R : residue f=if N=0 then 0 else c 0 := by
    rw [F,map_add,map_sum,residue_apply,ps_coeff_neg _ (by decide : (-1:ℤ)<0),zero_add]
    have E (d : ℕ) : residue (HahnSeries.single (-((d:ℤ)+1)) (c d))=if d=0 then c d else 0 := by
      have H : ((-1:ℤ) = -((d:ℤ)+1)) ↔ d=0 := by omega
      simp only [residue_apply,HahnSeries.coeff_single,H]
    simp only [E]
    cases N <;> simp
  rw [R,F,map_add,map_sum,add_mul,Finset.sum_mul,laurentSubst_ps]
  simp only [monomial_pull s s0 s1 u eu]
  change residue (HahnSeries.ofPowerSeries ℤ K (subAt s s0 g)*
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative K s)+_)=_
  rw [←map_mul]
  exact MixedAbelResidueParameter.finite_principal_part u _ c N

#print axioms laurentSubst_ps
#print axioms residue_transport

end
end MagicSquareCenter.MixedAbelGlobalDisk
