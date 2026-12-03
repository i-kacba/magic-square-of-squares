import MagicSquareResearch.MixedAbelInactiveCentersZero
import MagicSquareResearch.MixedAbelInactiveCentersInfinity

/-! Regularity of the entire differential at each inactive branch center. -/
namespace MagicSquareCenter.MixedAbelInactiveCenters

open Polynomial MixedAbelGlobalResidue MixedAbelTraceSupport MixedAbelRelation
open MixedCantorGeometry (Affine)
open scoped LaurentSeries PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "L" => K⸨X⸩
local notation "S" => PowerSeries K

private theorem t_ne : (T:L)≠0 := by simp

private theorem two_ne : (2:L)≠0 := by
  simpa only [map_ofNat] using
    (_root_.map_ne_zero (algebraMap K L)).2 (show (2:K)≠0 by norm_num)

omit [CharZero K] in
private def evenSeries (f : S) : S :=
  PowerSeries.mk fun n => (squareSubst (ps f)).coeff n

omit [CharZero K] in
private theorem ps_evenSeries (f : S) : ps (evenSeries f) = squareSubst (ps f) := by
  ext j
  by_cases hj : j<0
  · rw [ps_coeff_neg _ hj]
    rcases Int.even_or_odd j with ⟨i,E⟩|⟨i,E⟩
    · rw [show j=2*i by omega,squareSubst_coeff,ps_coeff_neg _ (by omega)]
    · rw [show j=2*i+1 by omega,squareSubst_coeff_odd]
  · lift j to ℕ using le_of_not_gt hj
    rw [HahnSeries.ofPowerSeries_apply_coeff,evenSeries,PowerSeries.coeff_mk]

omit [CharZero K] in
private theorem ps_X : ps (PowerSeries.X:S)=(T:L) := HahnSeries.ofPowerSeries_X

/-- At the inactive zero center, with the normalized branch parameter,
the full coefficient of the pulled back differential is a power series. -/
theorem inactive_zero_regular_form {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) (U : S) (U0 : U.constantCoeff≠0) :
    let W := logApprox (f : FractionRing Affine) c N
    ∃ B : S, sheet (squareSubst (finite 0 W.re)) (squareSubst (finite 0 W.im))
      (squareSubst (finite 0 (pRat A))) ((T:L)*squareSubst (ps U))*(2*T)=ps B := by
  dsimp only
  have xn : x≠0 := by intro Z; subst x; simp at hx
  obtain ⟨R,I,re,im⟩ := inactive_zero_log_regular h xn m n f rel c N
  obtain ⟨U',inv⟩ := ps_inverse U U0
  let V := aeval (PowerSeries.X+PowerSeries.C (0:K) : S) A
  let w := (T:L)*squareSubst (ps U)
  have vn : squareSubst (ps U)≠0 := (_root_.map_ne_zero squareSubst).2 (ps_ne_of_constant U0)
  have Uinv : (squareSubst (ps U))⁻¹=squareSubst (ps U') := by rw [←map_inv₀,inv]
  have twoN : (2:L)≠0 := two_ne
  have E : sheet (squareSubst (finite 0 (logApprox (f : FractionRing Affine) c N).re))
        (squareSubst (finite 0 (logApprox (f : FractionRing Affine) c N).im))
        (squareSubst (finite 0 (pRat A))) w*(2*T)=
      (squareSubst (ps R)+squareSubst (ps I)*w)*squareSubst (ps V)*squareSubst (ps U') := by
    rw [sheet,re,im,finite_poly,←Uinv]
    dsimp only [w,V]
    field_simp [t_ne,vn,twoN]
  rw [E]
  dsimp only [w]
  simp only [←ps_evenSeries,←ps_X,←ps_mul,←ps_add]
  exact ⟨_,rfl⟩

/-- At the inactive infinity center, the pole of x is absorbed by the
two powers in the regular differential. The entire coefficient is a
power series in the normalized ramified parameter. -/
theorem inactive_infinity_regular_form {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h true)^m)
    (c : Kˣ) (N : ℕ) (a b : K) (U : S) (U0 : U.constantCoeff≠0) :
    let W := logApprox (f : FractionRing Affine) c N
    ∃ B : S, sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
      (squareSubst (infinity (pRat (C a+C b*X))))
      (((T:L)^5)⁻¹*squareSubst (ps U))*(-2/T^3)=ps B := by
  dsimp only
  obtain ⟨R,I,re,im⟩ := inactive_infinity_log_regular h m n f rel c N
  obtain ⟨U',inv⟩ := ps_inverse U U0
  let w := ((T:L)^5)⁻¹*squareSubst (ps U)
  let A := squareSubst (infinity (pRat (C a+C b*X)))
  let J := PowerSeries.C a*PowerSeries.X+PowerSeries.C b
  let W := logApprox (f : FractionRing Affine) c N
  have vn : squareSubst (ps U)≠0 := (_root_.map_ne_zero squareSubst).2 (ps_ne_of_constant U0)
  have Uinv : (squareSubst (ps U))⁻¹=squareSubst (ps U') := by rw [←map_inv₀,inv]
  have twoN : (2:L)≠0 := two_ne
  have poly : (T:L)^2*A = squareSubst (ps J) := by
    have H := congrArg (squareSubst (K:=K)) (linear_at_infinity a b)
    simpa only [map_mul,squareSubst_T,A,J] using H
  have F : squareSubst (infinity W.re)+squareSubst (infinity W.im)*w =
      squareSubst (ps R)+(T:L)*squareSubst (ps (I*U)) := by
    rw [re,im]
    simp only [map_mul,map_pow,squareSubst_T]
    dsimp only [w]
    field_simp [t_ne]
  have D : A/(2*w)*(-2/(T:L)^3) = -squareSubst (ps J)*squareSubst (ps U') := by
    rw [←Uinv,←poly]
    dsimp only [w]
    field_simp [t_ne,vn,twoN]
  change ∃ B : S, sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im)) A w *
    (-2/(T:L)^3)=ps B
  have E : sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im)) A w *
      (-2/(T:L)^3)=
      (squareSubst (infinity W.re)+squareSubst (infinity W.im)*w)*(A/(2*w)*(-2/(T:L)^3)) := by
    unfold sheet
    simp only [div_eq_mul_inv,mul_assoc]
  rw [E,F,D]
  simp only [←ps_evenSeries,←ps_X,←ps_mul,←ps_add,←ps_neg]
  exact ⟨_,rfl⟩

#print axioms inactive_zero_regular_form
#print axioms inactive_infinity_regular_form

end
end MagicSquareCenter.MixedAbelInactiveCenters

