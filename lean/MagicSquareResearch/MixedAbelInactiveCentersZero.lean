import MagicSquareResearch.MixedAbelInactiveCenters

/-! The finite center is regular when both the moving point and its chosen
center lie on the infinity disk. -/
namespace MagicSquareCenter.MixedAbelInactiveCenters

open Polynomial MixedAbelGlobalResidue MixedAbelTraceSupport MixedAbelRelation MixedCantorLog
open MixedAbelSpecialization (modelPolynomial rationalLeft rationalCenterIdeal)
open MixedCantorGeometry (Affine mumford base)
open scoped LaurentSeries PowerSeries Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "L" => K⸨X⸩
local notation "S" => PowerSeries K

private def finiteSupport (x : ℚ) : ℚ[X] := eleven.u*seed.u*(X-C x)

private theorem finiteSupport_at_zero {x : ℚ} (xn : x≠0) : (finiteSupport x).eval 0≠0 := by
  have eleven₀ : eleven.u.eval 0 ≠ 0 := by
    norm_num [eleven,quad,poly,elevenConstant]
  have seed₀ : seed.u.eval 0 ≠ 0 := by norm_num [seed,quad,poly]
  unfold finiteSupport
  rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  exact mul_ne_zero (mul_ne_zero eleven₀ seed₀) (neg_ne_zero.mpr xn)

private theorem finiteSupport_power_mem {x y : ℚ} (m n : ℤ) :
    base ((finiteSupport x)^(n.toNat+(-n).toNat+(-m).toNat))∈rationalLeft x y false m n := by
  have E : eleven.u∣finiteSupport x := ⟨seed.u*(X-C x),by simp [finiteSupport,mul_assoc]⟩
  have A : seed.u∣finiteSupport x := ⟨eleven.u*(X-C x),by rw [finiteSupport]; ring⟩
  have P : (pointChart x y).u∣finiteSupport x :=
    ⟨eleven.u*seed.u,by simp [finiteSupport,pointChart]; ring⟩
  rw [pow_add,pow_add _ n.toNat,map_mul,map_mul,map_pow,map_pow,map_pow,rationalLeft,
    show rationalCenterIdeal false=(⊤:Ideal Affine) from rfl,←Ideal.one_eq_top,one_pow,one_mul]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow (base_mem_mumford_of_dvd E) _)
      (Ideal.pow_mem_pow (base_mem_mumford_of_dvd A) _))
    (Ideal.pow_mem_pow (base_mem_mumford_of_dvd P) _)

private abbrev zeroG : S :=
  aeval (PowerSeries.X+PowerSeries.C (0:K) : S) (modelPolynomial K)

omit [CharZero K] in
private theorem zero_eq : finite (0:K) (pRat (modelPolynomial K))*(1:L)^2=ps (zeroG (K:=K)) := by
  rw [one_pow,mul_one,finite_poly]

/-- At the inactive finite center both coefficients of the principal
function, and hence of any finite logarithm, have power series expansions
in the rational-line coordinate. -/
theorem inactive_zero_log_regular {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (xn : x≠0)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m)
    (c : Kˣ) (N : ℕ) :
    ∃ a b : S, finite 0 (logApprox (f : FractionRing Affine) c N).re=ps a ∧
      finite 0 (logApprox (f : FractionRing Affine) c N).im=ps b := by
  let k := n.toNat+(-n).toNat+(-m).toNat
  let p := (finiteSupport x)^k
  obtain ⟨z,_,E⟩ := function_mul_left_mem h false m n f rel (finiteSupport_power_mem m n)
  have pn : p.eval 0≠0 := by
    rw [show p=finiteSupport x^k from rfl,eval_pow]
    exact pow_ne_zero _ (finiteSupport_at_zero xn)
  have p0 : p≠0 := fun Z => pn (by rw [Z,eval_zero])
  obtain ⟨re,im⟩ := pair_coords_of_mul (K:=K) p0 E
  let q : K[X] := p.map (Rat.castHom K)
  let aeval0 (r : K[X]) : S := aeval (PowerSeries.X+PowerSeries.C (0:K) : S) r
  have Q : (aeval0 q).constantCoeff≠0 := by
    unfold aeval0
    rw [MixedAbelGlobalDisk.constant_aeval]
    simp only [map_add,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,zero_add]
    have Qe : q.eval ((Rat.castHom K) (0:ℚ))=(Rat.castHom K) (p.eval 0) := by
      change (p.map (Rat.castHom K)).eval ((Rat.castHom K) (0:ℚ))=_
      rw [eval_map_apply]
    have Qe' : q.eval 0=(Rat.castHom K) (p.eval 0) := by simpa only [map_zero] using Qe
    rw [Qe']
    exact (_root_.map_ne_zero (Rat.castHom K)).2 pn
  obtain ⟨inv,invEq⟩ := ps_inverse _ Q
  have F : functionToPair K (f : FractionRing Affine)∈regularPairs (finite 0) 1 zeroG zero_eq := by
    refine ⟨aeval0 (z.re.map (Rat.castHom K))*inv, aeval0 (z.im.map (Rat.castHom K))*inv,?_,?_⟩
    · rw [re,map_div₀,div_eq_mul_inv,finite_poly,finite_poly,
        show (ps (aeval0 q))⁻¹=ps inv from invEq,←ps_mul]
    · rw [im,one_mul,map_div₀,div_eq_mul_inv,finite_poly,finite_poly,
        show (ps (aeval0 q))⁻¹=ps inv from invEq,←ps_mul]
  obtain ⟨a,b,A,B⟩ := log_regular _ _ _ zero_eq F c N
  exact ⟨a,b,A,by simpa only [one_mul] using B⟩

/-- This is the rational-line residue used for the zero fibre in the
global sum. The linear differential factor may in fact be any polynomial. -/
theorem inactive_zero_resFinite {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (hx : 7∣x.den) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    resFinite 0 ((logApprox (f : FractionRing Affine) c N).im*pRat A)=0 := by
  have xn : x≠0 := by intro Z; subst x; simp at hx
  obtain ⟨u,v,_,V⟩ := inactive_zero_log_regular h xn m n f rel c N
  rw [resFinite_apply,map_mul,V,finite_poly,←ps_mul]
  exact ps_coeff_neg _ (by decide)

/-- The literal zero-fibre summand of the global residue theorem vanishes. -/
theorem inactive_zero_fibre {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (hx : 7∣x.den) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) {Y : L} (hY : Y≠0) :
    let W := logApprox (f : FractionRing Affine) c N
    fibreResidue W.re W.im (pRat A) 0 (decide ((modelPolynomial K).eval 0=0)) Y=0 := by
  dsimp only
  rw [fibre_residue_trace _ _ _ _ _ hY]
  exact inactive_zero_resFinite h hx m n f rel c N A

#print axioms inactive_zero_log_regular
#print axioms inactive_zero_resFinite
#print axioms inactive_zero_fibre

end
end MagicSquareCenter.MixedAbelInactiveCenters

