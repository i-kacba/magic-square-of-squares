import MagicSquareResearch.MixedChabautyDiskSeries
import MagicSquareResearch.MixedChabautyDiskCharts
import MagicSquareResearch.MixedGenusTwo

/-! The rational points in the selected reductions have the required small parameters. -/

namespace MagicSquareCenter.MixedChabautyDisk

open scoped PowerSeries
open MixedPairHalf

local instance primeSevenAtBridge : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]
local notation "Z₇" => ℤ_[7]

private theorem norm_small_of_num {x : ℚ} (h : 7∣x.num.natAbs) :
    ‖(x:Q₇)‖<1 := by
  have notDen : ¬7∣x.den := by
    intro hd
    have H := Nat.dvd_gcd h hd
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have D : ‖(x.den:Q₇)‖=1 := Padic.norm_natCast_eq_one_iff.mpr
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr notDen)
  have N : ‖(x.num:Q₇)‖<1 :=
    Padic.norm_intCast_lt_one_iff.mpr (Int.natCast_dvd.mpr h)
  rw [←x.num_div_den]
  push_cast
  rwa [norm_div,D,div_one]

private theorem norm_inverse_small_of_den {x : ℚ} (h : 7∣x.den) :
    ‖(x:Q₇)⁻¹‖<1 := by
  have notNum : ¬7∣x.num.natAbs := by
    intro hn
    have H := Nat.dvd_gcd hn h
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have N : ‖(x.num:Q₇)‖=1 := le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt
    (fun z => notNum (Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp z))))
  have D : ‖(x.den:Q₇)‖<1 := Padic.norm_natCast_lt_one_iff.mpr h
  rw [←x.num_div_den]
  push_cast
  rwa [inv_div,norm_div,N,div_one]

private theorem chart_parameter {x q : Q₇} (small : ‖x‖<1) (B : Z₇)
    (E : q^2=x*(1+x*(B:Q₇))) :
    ‖q‖≤(1:ℝ)/7 ∧ (q=0 ↔ x=0) := by
  have less : ‖x*(B:Q₇)‖<1 := by
    calc
      _ = ‖x‖*‖(B:Q₇)‖ := norm_mul _ _
      _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left B.property (norm_nonneg _)
      _ < _ := by simpa using small
  have hne : ‖(1:Q₇)‖≠‖x*(B:Q₇)‖ := by
    rw [norm_one]
    exact ne_of_gt less
  have N : ‖(1:Q₇)+x*(B:Q₇)‖=1 := by
    rw [Padic.add_eq_max_of_ne hne,norm_one,max_eq_left less.le]
  have E' : ‖q‖^2=‖x‖ := by rw [←norm_pow,E,norm_mul,N,mul_one]
  have qSmall : ‖q‖<1 := by
    by_contra! larger
    have H := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) larger
    nlinarith only [H,E',small]
  refine ⟨?_,?_⟩
  · have H := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p:=7) q (-1)).mpr
      (by simpa using qSmall)
    simpa [one_div] using H
  · have U : (1:Q₇)+x*(B:Q₇)≠0 := by intro hz; rw [hz,norm_zero] at N; norm_num at N
    constructor
    · intro hz
      have C : x*(1+x*(B:Q₇))=0 := by simpa [hz] using E.symm
      exact (mul_eq_zero.mp C).resolve_right U
    · intro hz
      have C : q^2=0 := by simpa [hz] using E
      by_contra hn
      exact pow_ne_zero 2 hn C

private theorem cast_curve_equation {x w : ℚ} (h : w^2=x*D x) :
    (w:Q₇)^2=(x:Q₇)*((x:Q₇)^4-16*(x:Q₇)^3+126*(x:Q₇)^2+80*(x:Q₇)+1) := by
  unfold D at h
  exact_mod_cast h

/-- On the affine residue disk the parameter is `w=y`, and it is zero
only at the rational center of that disk. -/
theorem affine_parameter {x w : ℚ} (h : w^2=x*D x) (hN : 7∣x.num.natAbs) :
    ‖(w:Q₇)‖≤(1:ℝ)/7 ∧ ((w:Q₇)=0 → x=0) := by
  have small := norm_small_of_num hN
  let z : Z₇ := ⟨(x:Q₇),small.le⟩
  let B : Z₇ := z^3-16*z^2+126*z+80
  have E : (w:Q₇)^2=(x:Q₇)*(1+(x:Q₇)*(B:Q₇)) := by
    have Q := cast_curve_equation h
    change (w:Q₇)^2=(x:Q₇)*(1+(x:Q₇)*((x:Q₇)^3-16*(x:Q₇)^2+126*(x:Q₇)+80))
    linear_combination Q
  obtain ⟨bound,zero⟩ := chart_parameter small B E
  exact ⟨bound,fun z => by exact_mod_cast zero.mp z⟩

/-- On the infinity residue disk the parameter `w/x³` is small and
nonzero at every point supplied on the original affine chart. -/
theorem infinity_parameter {x w : ℚ} (h : w^2=x*D x) (hD : 7∣x.den) :
    ‖(w:Q₇)/(x:Q₇)^3‖≤(1:ℝ)/7 ∧ (w:Q₇)/(x:Q₇)^3≠0 := by
  have x0 : x≠0 := by
    intro E
    subst x
    simp at hD
  have xn : (x:Q₇)≠0 := by exact_mod_cast x0
  let v := (x:Q₇)⁻¹
  have small : ‖v‖<1 := norm_inverse_small_of_den hD
  let z : Z₇ := ⟨v,small.le⟩
  let B : Z₇ := -16+126*z+80*z^2+z^3
  have E : ((w:Q₇)/(x:Q₇)^3)^2=v*(1+v*(B:Q₇)) := by
    have Q := inverse_coordinate_equation xn (cast_curve_equation h)
    change ((w:Q₇)/(x:Q₇)^3)^2=(infinityPolynomial Q₇).eval v at Q
    change ((w:Q₇)/(x:Q₇)^3)^2=v*(1+v*(-16+126*v+80*v^2+v^3))
    simp [infinityPolynomial] at Q
    linear_combination Q
  obtain ⟨bound,zero⟩ := chart_parameter small B E
  exact ⟨bound,fun z => inv_ne_zero xn (zero.mp z)⟩

/-- Regard the coefficients of an integral differential as elements of `ℚ₇`. -/
noncomputable def coefficients (W : Z₇⟦X⟧) (n : ℕ) : Q₇ :=
  (PowerSeries.coeff n W : Z₇)

theorem primitive_of_unit_form {W : Z₇⟦X⟧} (h : IsUnit W.constantCoeff) {q : Q₇}
    (small : ‖q‖≤(1:ℝ)/7) : primitive (coefficients W) q=0 ↔ q=0 := by
  have hc (n : ℕ) : ‖coefficients W n‖≤1 := (PowerSeries.coeff n W).property
  have h0 : ‖coefficients W 0‖=1 := by
    change ‖((PowerSeries.coeff 0 W:Z₇):Q₇)‖=1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PadicInt.isUnit_iff.mp h : ‖W.constantCoeff‖=1)
  exact primitive_eq_zero_iff hc h0 small

/-- The remaining global input is vanishing of the two analytic primitives on the
rational points, for the integral forms supplied by the two chart lemmas. -/
theorem disk_uniqueness_of_primitive_vanishing (W₀ WInf : Z₇⟦X⟧)
    (unit₀ : IsUnit W₀.constantCoeff) (unitInf : IsUnit WInf.constantCoeff)
    (vanish₀ : ∀ x w : ℚ, w^2=x*D x → 7∣x.num.natAbs →
      primitive (coefficients W₀) (w:Q₇)=0)
    (vanishInf : ∀ x w : ℚ, w^2=x*D x → 7∣x.den →
      primitive (coefficients WInf) ((w:Q₇)/(x:Q₇)^3)=0) :
    MixedGenusTwo.DiskUniqueness := by
  intro x w H disks
  rcases disks with atZero|atInfinity
  · obtain ⟨small,zero⟩ := affine_parameter H atZero
    exact zero ((primitive_of_unit_form unit₀ small).mp (vanish₀ x w H atZero))
  · obtain ⟨small,nonzero⟩ := infinity_parameter H atInfinity
    exact (nonzero ((primitive_of_unit_form unitInf small).mp (vanishInf x w H atInfinity))).elim

#print axioms affine_parameter
#print axioms infinity_parameter
#print axioms disk_uniqueness_of_primitive_vanishing

end MagicSquareCenter.MixedChabautyDisk
