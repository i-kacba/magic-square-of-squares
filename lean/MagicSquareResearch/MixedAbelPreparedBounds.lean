import MagicSquareResearch.MixedAbelPrepared
import MagicSquareResearch.MixedAbelLaurent

/-! Gauss bounds for the quotient of a small integral numerator by a
denominator with nonzero reduction. -/
namespace MagicSquareCenter.MixedAbelPrepared
open Filter Topology MixedAbelBoundary
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

/-- Multiplying f(z) by z^-d v(1/z). For a given exponent k the two
nonnegative indices start at the positive and negative parts of k+d. -/
def quotientCoeff (d : ℕ) (f v : O⟦X⟧) (k : ℤ) : K :=
  ∑' n : ℕ, (f.coeff (n+(k+d).toNat):K)*(v.coeff (n+(-(k+d)).toNat):K)

private theorem quotient_bound (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/7) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (k : ℤ) :
    ‖quotientCoeff d f v k‖≤((1:ℝ)/7)*ρ^(-(k+d)).toNat := by
  let A := (k+d).toNat
  let B := (-(k+d)).toNat
  let t (n : ℕ) : K := (f.coeff (n+A):K)*(v.coeff (n+B):K)
  let M := ((1:ℝ)/7)*ρ^B
  have pos : 0≤M := by dsimp [M]; positivity
  have bound (n : ℕ) : ‖t n‖≤M*ρ^n := by
    change ‖(f.coeff (n+A):K)*(v.coeff (n+B):K)‖≤_
    rw [norm_mul,←PadicInt.norm_def,←PadicInt.norm_def]
    calc
      _ ≤ ((1:ℝ)/7)*ρ^(n+B) :=
        mul_le_mul (small _) (decay _) (norm_nonneg _) (by norm_num)
      _ = M*ρ^n := by dsimp [M]; rw [pow_add]; ring
  have S := ((summable_geometric_of_lt_one rp.le rs).mul_left M).of_norm_bounded bound
  have finite (s : Finset ℕ) : ‖∑ n ∈ s,t n‖≤M := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert n s h ih =>
      rw [Finset.sum_insert h]
      exact (Padic.nonarchimedean _ _).trans (max_le
        ((bound n).trans (mul_le_of_le_one_right pos (pow_le_one₀ rp.le rs.le))) ih)
  exact le_of_tendsto S.hasSum.norm (Eventually.of_forall finite)

private theorem abs_tendsto : Tendsto Int.natAbs cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  rw [eventually_cofinite]
  apply (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset
  intro i hi
  change ¬ (n ≤ i.natAbs) at hi
  exact Set.mem_Icc.mpr ⟨by omega, by omega⟩

/-- A single interior radius controls every coefficient; the weighted
sequence also tends to zero at both ends, as required for convolution. -/
theorem quotient_circle_summable (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/7) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (lower : ℝ) (low : lower<1) :
    ∃ R : ℝ, lower<R ∧ R<1 ∧ gaussBound (quotientCoeff d f v) R (1/2) ∧
      Summable (fun k : ℤ => ‖quotientCoeff d f v k‖*R^k) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff d f v k‖*R^k) cofinite (𝓝 0) := by
  let a := quotientCoeff d f v
  have bound := quotient_bound d f v rp rs small decay
  have unif (i : ℤ) : ‖a i‖≤(1:ℝ)/7 :=
    (bound i).trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ rp.le rs.le))
  have neg (n : ℕ) : ‖a (-(n:ℤ))‖≤((1:ℝ)/7/ρ^d)*ρ^n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos rp d)]
    calc
      _ ≤ (((1:ℝ)/7)*ρ^(-( -(n:ℤ)+d)).toNat)*ρ^d :=
        mul_le_mul_of_nonneg_right (bound _) (pow_nonneg rp.le _)
      _ = ((1:ℝ)/7)*ρ^((-( -(n:ℤ)+d)).toNat+d) := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le rs.le (by omega)) (by norm_num)
  obtain ⟨r,r0,r1,_,nr⟩ := interior_radius (fun n => a n) (fun n => a (-(n:ℤ)))
    rp rs (fun _ => unif _) (fun _ => unif _) neg
  let b := max lower r
  let R := (1+b)/2
  have bl : b<1 := max_lt low r1
  have br : b<R := by dsimp [R]; linarith
  have rg : r<R := (le_max_right lower r).trans_lt br
  have R0 := r0.trans rg
  have R1 : R<1 := by dsimp [R]; linarith
  let s := max R (r/R)
  have s0 : 0≤s := R0.le.trans (le_max_left ..)
  have s1 : s<1 := max_lt R1 ((div_lt_one R0).mpr rg)
  have weighted (i : ℤ) : ‖a i‖*R^i≤(1/2)*s^i.natAbs := by
    cases i with
    | ofNat n =>
      change ‖a (n:ℤ)‖*R^(n:ℤ)≤(1/2)*s^n
      rw [zpow_natCast]
      exact mul_le_mul ((unif _).trans (by norm_num)) (pow_le_pow_left₀ R0.le (le_max_left ..) _)
        (pow_nonneg R0.le _) (by norm_num)
    | negSucc n =>
      change ‖a (-((n+1:ℕ):ℤ))‖*R^(-((n+1:ℕ):ℤ))≤(1/2)*s^(n+1)
      rw [zpow_neg,zpow_natCast]
      calc
        _ ≤ ((1/2)*r^(n+1))*(R^(n+1))⁻¹ :=
          mul_le_mul_of_nonneg_right (nr _) (by positivity)
        _ = (1/2)*(r/R)^(n+1) := by rw [div_pow r R,div_eq_mul_inv (r^_) (R^_),mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right ..) _) (by norm_num)
  refine ⟨R,(le_max_left lower r).trans_lt br,R1,?_,?_,?_⟩
  · intro i
    rw [zpow_neg,←div_eq_mul_inv,le_div_iff₀ (zpow_pos R0 i)]
    exact (weighted i).trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ s0 s1.le))
  · have geo : Summable (fun i : ℤ => s^i.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      simpa only [Int.natAbs_natCast,Int.natAbs_neg] using
        And.intro (summable_geometric_of_lt_one s0 s1) (summable_geometric_of_lt_one s0 s1)
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (zpow_nonneg R0.le i))
      weighted (geo.mul_left (1/2:ℝ))
  · apply squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (zpow_nonneg R0.le _)) weighted
    simpa only [Function.comp_apply,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one s0 s1).comp abs_tendsto).const_mul (1/2:ℝ)

theorem quotient_circle_after (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/7) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (lower : ℝ) (low : lower<1) :
    ∃ R : ℝ, lower<R ∧ R<1 ∧ gaussBound (quotientCoeff d f v) R (1/2) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff d f v k‖*R^k) cofinite (𝓝 0) := by
  obtain ⟨R,lo,hi,hb,_,tail⟩ := quotient_circle_summable d f v rp rs small decay lower low
  exact ⟨R,lo,hi,hb,tail⟩

/-- For an integral numerator divisible by seven and a denominator with
nonzero reduction, the numerator F and polynomial P represent the same
fraction, and the certified Laurent coefficients meet the convolution bounds. -/
theorem small_fraction_summable (A b N : O⟦X⟧) (hA : A=PowerSeries.C (7:O)*N)
    (hb : b.map (IsLocalRing.residue O)≠0) (lower : ℝ) (low : lower<1) :
    ∃ (P : Polynomial O) (F v : O⟦X⟧) (R : ℝ),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ b*F=A*(P:O⟦X⟧) ∧
      (P.reverse:O⟦X⟧)*v=1 ∧ lower<R ∧ R<1 ∧ gaussBound (quotientCoeff P.natDegree F v) R (1/2) ∧
      Summable (fun k : ℤ => ‖quotientCoeff P.natDegree F v k‖*R^k) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff P.natDegree F v k‖*R^k) cofinite (𝓝 0) := by
  obtain ⟨P,u,v,ρ,hP,e,inv,rp,rs,decay⟩ := prepared_inverse b hb
  let G := N*(↑u⁻¹:O⟦X⟧)
  let F := PowerSeries.C (7:O)*G
  have sm (i : ℕ) : ‖F.coeff i‖≤(1:ℝ)/7 := by
    change ‖PowerSeries.coeff i (PowerSeries.C (7:O)*G)‖≤_
    rw [PowerSeries.coeff_C_mul,norm_mul,show ‖(7:O)‖=(1:ℝ)/7 from by
      simpa [one_div] using PadicInt.norm_p (p:=7)]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  obtain ⟨R,Rp,Rs,bound,sums,tail⟩ := quotient_circle_summable P.natDegree F v rp rs sm decay lower low
  refine ⟨P,F,v,R,hP,?_,inv,Rp,Rs,bound,sums,tail⟩
  rw [e,hA]
  dsimp only [F,G]
  calc
    _ = (PowerSeries.C (7:O)*N)*(P:O⟦X⟧)*((u:O⟦X⟧)*↑u⁻¹) := by ring
    _ = _ := by rw [Units.mul_inv,mul_one]

theorem small_fraction_circle_after (A b N : O⟦X⟧) (hA : A=PowerSeries.C (7:O)*N)
    (hb : b.map (IsLocalRing.residue O)≠0) (lower : ℝ) (low : lower<1) :
    ∃ (P : Polynomial O) (F v : O⟦X⟧) (R : ℝ),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ b*F=A*(P:O⟦X⟧) ∧
      (P.reverse:O⟦X⟧)*v=1 ∧ lower<R ∧ R<1 ∧ gaussBound (quotientCoeff P.natDegree F v) R (1/2) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff P.natDegree F v k‖*R^k) cofinite (𝓝 0) := by
  obtain ⟨P,F,v,R,hP,e,i,rp,rs,hb,_,tail⟩ := small_fraction_summable A b N hA hb lower low
  exact ⟨P,F,v,R,hP,e,i,rp,rs,hb,tail⟩

theorem quotient_circle (d : ℕ) (f v : O⟦X⟧) {ρ : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/7) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) :
    ∃ R : ℝ, 0<R ∧ R<1 ∧ gaussBound (quotientCoeff d f v) R (1/2) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff d f v k‖*R^k) cofinite (𝓝 0) :=
  quotient_circle_after d f v rp rs small decay 0 (by norm_num)

theorem small_fraction_circle (A b N : O⟦X⟧) (hA : A=PowerSeries.C (7:O)*N)
    (hb : b.map (IsLocalRing.residue O)≠0) :
    ∃ (P : Polynomial O) (F v : O⟦X⟧) (R : ℝ),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ b*F=A*(P:O⟦X⟧) ∧
      (P.reverse:O⟦X⟧)*v=1 ∧ 0<R ∧ R<1 ∧ gaussBound (quotientCoeff P.natDegree F v) R (1/2) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff P.natDegree F v k‖*R^k) cofinite (𝓝 0) :=
  small_fraction_circle_after A b N hA hb 0 (by norm_num)

#print axioms small_fraction_summable
#print axioms small_fraction_circle_after
#print axioms small_fraction_circle
#print axioms quotient_circle
end
end MagicSquareCenter.MixedAbelPrepared
