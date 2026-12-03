import MagicSquareResearch.MixedAbelGlobalDiskLaurent
import MagicSquareResearch.MixedChabautyDiskCharts

/-! Identification of the normalized global charts with local disk coordinates. -/
namespace MagicSquareCenter.MixedAbelGlobalDisk

open Polynomial MixedAbelGlobalResidue MixedChabautyDisk
open scoped PowerSeries LaurentSeries Classical BigOperators

noncomputable section

variable {K : Type*} [Field K]
local notation "Xₚ" => (PowerSeries.X : K⟦X⟧)

theorem ps_X : ps Xₚ=(T:K⸨X⸩) := HahnSeries.ofPowerSeries_X

theorem ps_C (c : K) : ps (PowerSeries.C c)=scalar c := psAlg.commutes c

theorem ps_add (f g : K⟦X⟧) : ps (f+g)=ps f+ps g := map_add (HahnSeries.ofPowerSeries ℤ K) f g

theorem ps_mul (f g : K⟦X⟧) : ps (f*g)=ps f*ps g := map_mul (HahnSeries.ofPowerSeries ℤ K) f g

theorem ps_pow (f : K⟦X⟧) (n : ℕ) : ps (f^n)=(ps f)^n := map_pow (HahnSeries.ofPowerSeries ℤ K) f n

theorem ps_neg (f : K⟦X⟧) : ps (-f)= -ps f := map_neg (HahnSeries.ofPowerSeries ℤ K) f

theorem ps_two : ps (2:K⟦X⟧)=(2:K⸨X⸩) := map_ofNat (HahnSeries.ofPowerSeries ℤ K) 2

theorem ps_aeval (x : K⟦X⟧) (g : K[X]) :
    ps (aeval x g)=aeval (ps x) g :=
  (Polynomial.aeval_algHom_apply psAlg x g).symm

theorem ps_square_subst (u : K⟦X⟧) : ps (u.subst (Xₚ^2))=squareSubst (ps u) := by
  ext j
  rcases Int.even_or_odd' j with ⟨i,rfl|rfl⟩
  · rw [squareSubst_coeff]
    by_cases hi : i<0
    · rw [ps_coeff_neg _ (by omega),ps_coeff_neg _ hi]
    · lift i to ℕ using le_of_not_gt hi
      have E : (2*(i:ℤ))=((2*i:ℕ):ℤ) := by norm_cast
      have Q : 2*i/2=i := by omega
      rw [E,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_subst_X_pow (by decide : 2≠0),if_pos (dvd_mul_right 2 i),
        Q,Algebra.algebraMap_self,RingHom.id_apply]
  · rw [squareSubst_coeff_odd]
    by_cases hi : i<0
    · exact ps_coeff_neg _ (by omega)
    · lift i to ℕ using le_of_not_gt hi
      have E : 2*(i:ℤ)+1=((2*i+1:ℕ):ℤ) := by norm_cast
      have Q : ¬2∣2*i+1 := by omega
      rw [E,HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_subst_X_pow (by decide : 2≠0),if_neg Q]

theorem unramified_power_equation (g : K[X]) (c : K) (Y : K⟦X⟧)
    (H : (ps Y)^2=finite c (pRat g)) :
    Y^2=aeval (PowerSeries.C c+Xₚ) g := by
  apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
  simpa only [map_pow,←add_comm (PowerSeries.C c) Xₚ,finite_poly] using H

theorem ramified_power_equation (g : K[X]) (c : K) (U : K⟦X⟧)
    (H : ((T:K⸨X⸩)*squareSubst (ps U))^2=squareSubst (finite c (pRat g))) :
    (Xₚ*U.subst (Xₚ^2))^2=aeval (PowerSeries.C c+Xₚ^2) g := by
  apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
  have E : squareSubst (finite c (pRat g))=aeval (ps (PowerSeries.C c+Xₚ^2)) g := by
    rw [finite_poly,ps_aeval,←Polynomial.aeval_algHom_apply]
    change aeval (squareSubst (HahnSeries.ofPowerSeries ℤ K (Xₚ+PowerSeries.C c))) g=_
    simp only [map_add,map_pow,ps_X,ps_C,squareSubst_T,
      show ∀ a : K, squareSubst (scalar a)=scalar a from squareSubst.commutes, add_comm]
  change (HahnSeries.ofPowerSeries ℤ K) ((Xₚ*U.subst (Xₚ^2))^2)=ps (aeval (PowerSeries.C c+Xₚ^2) g)
  rw [map_pow,map_mul]
  change (ps Xₚ*ps (U.subst (Xₚ^2)))^2=ps (aeval (PowerSeries.C c+Xₚ^2) g)
  rw [ps_X,ps_square_subst,ps_aeval,←E]
  exact H

theorem laurent_chain_power (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0)
    (f : K⟦X⟧) :
    ps (PowerSeries.derivative K (subAt s s0 f)) =
      laurentSubst s s0 s1 (ps (PowerSeries.derivative K f))*ps (PowerSeries.derivative K s) := by
  rw [laurentSubst_ps,subAt_eq,subAt_eq,PowerSeries.derivative_subst (.of_constantCoeff_zero s0)]
  exact map_mul (HahnSeries.ofPowerSeries ℤ K) _ _

theorem rational_polynomial (e : RatFunc K →ₐ[K] K⸨X⸩) (p : K[X]) :
    e (pRat p)=aeval (e RatFunc.X) p := by
  let i : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  have E : e.comp i=aeval (e RatFunc.X) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,aeval_X]
    exact congrArg e RatFunc.algebraMap_X
  exact DFunLike.congr_fun E p

/-- Every rational function of the line has the usual numerator/denominator
expansion in any chart. Its abscissa determines the homomorphism. -/
theorem rational_apply (e : RatFunc K →ₐ[K] K⸨X⸩) (r : RatFunc K) :
    e r=aeval (e RatFunc.X) r.num / aeval (e RatFunc.X) r.denom := by
  nth_rw 1 [←RatFunc.num_div_denom r]
  change e (pRat r.num/pRat r.denom)=_
  rw [map_div₀,rational_polynomial,rational_polynomial]

/-- In particular, polynomial expressions in a rational function are
transported by the same Laurent substitution, at every truncation order. -/
theorem polynomial_transport (s : K⟦X⟧) (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0)
    (r : K⸨X⸩) (c : K) (p : K[X]) :
    laurentSubst s s0 s1 (aeval (r/scalar c-1) p)=
      aeval (laurentSubst s s0 s1 r/scalar c-1) p := by
  rw [←Polynomial.aeval_algHom_apply,map_sub,map_div₀,map_one,
    show laurentSubst s s0 s1 (scalar c)=scalar c from (laurentSubst s s0 s1).commutes c]

variable [CharZero K]

/-- Rational-function multiples of the differential on a finite chart.
The local coefficient uses the ordinary differential or the regularized
differential on a y-parameter chart. -/
theorem finite_chart_residue (e : RatFunc K →ₐ[K] K⸨X⸩) (s : K⟦X⟧)
    (s0 : s.constantCoeff=0) (s1 : s.coeff 1≠0)
    {X Y x y w : K⟦X⟧} (eX : e RatFunc.X=ps X)
    (hx : subAt s s0 X=x) (hy : subAt s s0 Y=y) (yn : y≠0)
    (a b : K) (r₀ r₁ : RatFunc K)
    (hw : w*(2*y)=(PowerSeries.C a+PowerSeries.C b*x)*PowerSeries.derivative K x) :
    residue ((laurentSubst s s0 s1 (e r₀)+laurentSubst s s0 s1 (e r₁)*ps y)*ps w)=
      residue (sheet (e r₀) (e r₁) (e (RatFunc.C a+RatFunc.C b*RatFunc.X)) (ps Y)*
        ps (PowerSeries.derivative K X)) := by
  let L := laurentSubst s s0 s1
  let A := RatFunc.C a+RatFunc.C b*RatFunc.X
  have C₁ (z : K) : e (RatFunc.C z)=scalar z := e.commutes z
  have C₂ (z : K) : L (scalar z)=scalar z := L.commutes z
  have E : L (e A)=ps (PowerSeries.C a+PowerSeries.C b*x) := by
    change L (e (RatFunc.C a+RatFunc.C b*RatFunc.X))=_
    simp only [map_add,map_mul,C₁,C₂,eX,show ∀ f, L (ps f)=ps (subAt s s0 f) from
      laurentSubst_ps s s0 s1,hx,ps_C]
  have F : L (ps Y)=ps y :=
    (laurentSubst_ps s s0 s1 Y).trans (congrArg (HahnSeries.ofPowerSeries ℤ K) hy)
  have D := laurent_chain_power s s0 s1 X
  rw [hx] at D
  have W := congrArg (HahnSeries.ofPowerSeries ℤ K) hw
  change _ = _ at W
  simp only [map_mul,map_ofNat] at W
  have yN : ps y≠0 := fun Z =>
    yn (HahnSeries.ofPowerSeries_injective (Z.trans (map_zero _).symm))
  have twoN : (2:K⸨X⸩)≠0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K K⸨X⸩)).2 (show (2:K)≠0 by norm_num)
  have Q : ps w=L (e A)/(2*ps y)*
      (L (ps (PowerSeries.derivative K X))*ps (PowerSeries.derivative K s)) := by
    rw [←D,E,div_mul_eq_mul_div]
    exact (eq_div_iff (mul_ne_zero twoN yN)).mpr W
  let G := sheet (e r₀) (e r₁) (e A) (ps Y)*ps (PowerSeries.derivative K X)
  calc
    _ = residue (L G * ps (PowerSeries.derivative K s)) := by
      dsimp only [G,sheet]
      simp only [map_mul,map_add,map_div₀,map_ofNat,F]
      rw [Q]
      apply congrArg residue
      dsimp only [L]
      ring
    _ = _ := residue_transport s s0 s1 G

/-- Sum transported disk residues over the same fibres as the global
trace. The finite set can include fibres with a cancelling pair of residues. -/
theorem sum_transported_residues (r₀ r₁ A : RatFunc K) (hsplit : (r₁*A).denom.Splits)
    (s : Finset K) (hs : (r₁*A).denom.roots.toFinset⊆s)
    (ramified : K → Bool) (y : K → K⸨X⸩) (hy : ∀ c ∈ s, y c≠0)
    {U : K⸨X⸩} (hU : U≠0)
    (disk : K → K) (diskInfinity : K)
    (hDisk : ∀ c ∈ s, disk c=fibreResidue r₀ r₁ A c (ramified c) (y c))
    (hInfinity : diskInfinity=
      residue (sheet (squareSubst (infinity r₀)) (squareSubst (infinity r₁))
        (squareSubst (infinity A)) (((T:K⸨X⸩)^5)⁻¹*squareSubst U) *(-2/T^3))) :
    (∑ c∈s, disk c)+diskInfinity=0 := by
  rw [Finset.sum_congr rfl hDisk,hInfinity]
  exact sum_curve_residues r₀ r₁ A hsplit s hs ramified y hy hU

#print axioms sum_transported_residues
#print axioms ps_square_subst
#print axioms ramified_power_equation
#print axioms rational_apply
#print axioms polynomial_transport
#print axioms finite_chart_residue

end
end MagicSquareCenter.MixedAbelGlobalDisk
