import MagicSquareResearch.Edge01AbelAnnularBounds
import MagicSquareResearch.Edge01AbelLocalResidues
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! Gauss estimates for the finite logarithm error with the signed poles of model 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Filter Topology
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

def convolution (a b : ℤ → K) (j : ℤ) := ∑' i, a i*b (j-i)

private theorem cauchy_bound {a b : ℤ → K} {R A B : ℝ} (rp : 0<R)
    (a₀ : 0≤A) (b₀ : 0≤B)
    (tail : Tendsto (fun i => ‖a i‖*R^i) cofinite (𝓝 0))
    (ha : gaussBound a R A) (hb : gaussBound b R B) :
    gaussBound (convolution a b) R (A*B) := by
  intro k
  have weight (i : ℤ) : R^(-(k-i))=R^i*R^(-k) := by
    rw [←zpow_add₀ rp.ne']
    congr 1
    omega
  have S : Summable (fun i : ℤ => a i*b (k-i)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have term (i : ℤ) : ‖a i*b (k-i)‖≤(‖a i‖*R^i)*(B*R^(-k)) := by
      rw [norm_mul]
      calc
        _ ≤ ‖a i‖*(B*R^(-(k-i))) := mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
        _ = _ := by rw [weight]; ring
    apply squeeze_zero (fun i => norm_nonneg _) term
    simpa only [zero_mul] using tail.mul_const (B*R^(-k))
  have term (i : ℤ) : ‖a i*b (k-i)‖≤A*B*R^(-k) := by
    rw [norm_mul]
    calc
      _ ≤ (A*R^(-i))*(B*R^(-(k-i))) :=
        mul_le_mul (ha _) (hb _) (norm_nonneg _) (mul_nonneg a₀ (zpow_nonneg rp.le _))
      _ = A*B*(R^(-i)*R^(-(k-i))) := by ring
      _ = _ := by rw [←zpow_add₀ rp.ne',show -i+-(k-i) = -k by omega]
  have sums (s : Finset ℤ) : ‖∑ i∈s,a i*b (k-i)‖≤A*B*R^(-k) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,norm_zero]; positivity
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (Padic.nonarchimedean _ _).trans (max_le (term _) ih)
  exact le_of_tendsto S.hasSum.norm (Eventually.of_forall sums)

def iterated (a b : ℤ → K) : ℕ → ℤ → K
  | 0 => b
  | n+1 => convolution a (iterated a b n)

theorem negative_log_error {a b : ℤ → K} {R B : ℝ} (rp : 0<R) (b₀ : 0≤B)
    (tail : Tendsto (fun i => ‖a i‖*R^i) cofinite (𝓝 0))
    (ha : gaussBound a R (1/2)) (hb : gaussBound b R B) :
    (∀ n : ℕ, Tendsto (fun j => iterated a b j (-((n:ℤ)+2))) atTop (𝓝 0)) ∧
    ∀ j n : ℕ, ‖iterated a b j (-((n:ℤ)+2))‖≤(B*R^2)*R^n := by
  have powers (j : ℕ) : gaussBound (iterated a b j) R (((1:ℝ)/2)^j*B) := by
    induction j with
    | zero => simpa [iterated] using hb
    | succ j ih =>
      have H := cauchy_bound rp (by norm_num : (0:ℝ)≤1/2) (by positivity) tail ha ih
      simpa only [iterated,pow_succ',mul_assoc] using H
  have coeff (j n : ℕ) : ‖iterated a b j (-((n:ℤ)+2))‖≤
      ((1:ℝ)/2)^j*((B*R^2)*R^n) := by
    have H := powers j (-((n:ℤ)+2))
    rw [neg_neg,zpow_add₀ rp.ne',zpow_natCast,zpow_ofNat] at H
    convert H using 1
    ring
  have point (n : ℕ) : Tendsto (fun j => iterated a b j (-((n:ℤ)+2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun j => coeff j n)
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_const ((B*R^2)*R^n)
  have uniform (j n : ℕ) : ‖iterated a b j (-((n:ℤ)+2))‖≤(B*R^2)*R^n :=
    (coeff j n).trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  exact ⟨point,uniform⟩

private theorem regular_representation (w : BoundedDisk43) :
    ∃ (c : K) (s : Series), diskFrac43 w=embedScalar c*embedSeries s := by
  obtain ⟨n,s,hs⟩ := IsLocalization.Away.surj uniformizer43 w
  have p : embedScalar (43:K)=embedSeries uniformizer43 := by
    change diskFrac43 (diskScalar43 (((43:O):K)))=_
    rw [diskScalar43_integral]
    rfl
  change w*(includeSeries43 uniformizer43)^n=includeSeries43 s at hs
  have E := congrArg diskFrac43 hs
  rw [map_mul,map_pow,←show embedSeries uniformizer43=diskFrac43 (includeSeries43 uniformizer43) from rfl,←p] at E
  let c := ((43:K)^n)⁻¹
  have hn : (43:K)^n≠0 := pow_ne_zero _ (by norm_num)
  have ne : (embedScalar (43:K))^n≠0 := by
    rw [←map_pow]
    exact ((isUnit_iff_ne_zero.mpr hn).map embedScalar).ne_zero
  refine ⟨c,s,?_⟩
  apply mul_right_cancel₀ ne
  rw [E,show embedScalar c=((embedScalar (43:K))^n)⁻¹ from by simp [c]]
  rw [mul_right_comm,inv_mul_cancel₀ ne,one_mul]
  rfl

private theorem norm_moment (s : List (ℤ × K)) {R : ℝ} (R₀ : 0≤R)
    (small : ∀ a∈s, ‖a.2‖≤R) (n : ℕ) : ‖signedMoment s n‖≤R^n := by
  induction s with
  | nil => simpa only [signedMoment,List.map_nil,List.sum_nil,norm_zero] using pow_nonneg R₀ n
  | cons a t ih =>
    change ‖(a.1:K)*a.2^n+signedMoment t n‖≤R^n
    apply (Padic.nonarchimedean _ _).trans
    apply max_le _ (ih (fun p hp => small p (List.mem_cons_of_mem _ hp)))
    rw [norm_mul,norm_pow]
    simpa only [one_mul] using mul_le_mul (Padic.norm_int_le_one a.1)
      (pow_le_pow_left₀ (norm_nonneg _) (small a (List.mem_cons_self ..)) n)
      (by positivity) zero_le_one

/-- Coefficients of an integral analytic term and the exterior expansions of
the indicated simple poles. -/
def polarCoefficients (c : K) (W : Series) (s : List (ℤ × K)) (i : ℤ) : K :=
  if 0 ≤ i then c*((PowerSeries.coeff (R:=O) i.toNat W:O):K) else signedMoment s ((-i-1).toNat)

theorem polar_gauss (w : BoundedDisk43) (s : List (ℤ × K)) {R : ℝ} (R₀ : 0<R)
    (R₁ : R<1) (small : ∀ a∈s, ‖a.2‖≤R) :
    ∃ (c : K) (W : Series) (B : ℝ), 0≤B ∧ diskFrac43 w=embedScalar c*embedSeries W ∧
      gaussBound (polarCoefficients c W s) R B ∧
      ∀ n : ℕ, polarCoefficients c W s (-((n:ℤ)+2))=signedMoment s (n+1) := by
  obtain ⟨c,W,H⟩ := regular_representation w
  let B := max ‖c‖ (1/R)
  refine ⟨c,W,B,(norm_nonneg c).trans (le_max_left ..),H,?_,?_⟩
  · intro j
    by_cases hj : 0≤j
    · have hR : 1≤R^(-j) := by
        rw [←Int.toNat_of_nonneg hj,zpow_neg,zpow_natCast,←one_div,le_div_iff₀ (pow_pos R₀ _),one_mul]
        exact pow_le_one₀ R₀.le R₁.le
      rw [polarCoefficients,if_pos hj,norm_mul]
      calc
        _ ≤ ‖c‖*1 := mul_le_mul_of_nonneg_left (W.coeff j.toNat).property (norm_nonneg _)
        _ ≤ _ := mul_le_mul (le_max_left ..) hR zero_le_one ((norm_nonneg _).trans (le_max_left ..))
    · have hn : 0≤-j-1 := by omega
      rw [polarCoefficients,if_neg hj]
      have h := norm_moment s R₀.le small (-j-1).toNat
      rw [←zpow_natCast,Int.toNat_of_nonneg hn,zpow_sub₀ R₀.ne',zpow_one] at h
      exact h.trans (by
        rw [div_eq_mul_inv,←one_div R,mul_comm (R^(-j))]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (zpow_nonneg R₀.le _))
  · intro n
    rw [polarCoefficients,if_neg (show ¬ 0 ≤ -((n:ℤ)+2) by omega),show (-(-((n:ℤ)+2))-1).toNat=n+1 by omega]

/-- The polar coefficients give the actual signed moment part of the
differential. Once the finite logarithm is represented by its coefficient
identity, the convolution error vanishes with a summable majorant. -/
theorem period_limit_of_finite_log (V : Series) (s : List (ℤ × K))
    (small : ∀ p∈s, ‖p.2‖<1) {R B : ℝ} (rp : 0<R) (rs : R<1) (b₀ : 0≤B)
    {a b : ℤ → K} (ha : gaussBound a R (1/2)) (hb : gaussBound b R B)
    (tail : Tendsto (fun i => ‖a i‖*R^i) cofinite (𝓝 0))
    (polar : ∀ n : ℕ, b (-((n:ℤ)+2))=signedMoment s (n+1))
    (L : ℕ → ℕ → K)
    (derivative : ∀ j n : ℕ, -((n+1:ℕ):K)*L j n=
      b (-((n:ℤ)+2))-iterated a b j (-((n:ℤ)+2))) :
    Tendsto (fun j => ∑' n, ((PowerSeries.coeff (R:=O) n V:O):K)*L j n) atTop
      (𝓝 (-((s.map fun p => (p.1:K)*period V p.2).sum))) := by
  obtain ⟨point,uniform⟩ := negative_log_error rp b₀ tail ha hb
  exact signed_period_limit V s small L (fun j n => iterated a b j (-((n:ℤ)+2)))
    rp.le rs (by simpa only [polar] using derivative) uniform point

#print axioms negative_log_error
#print axioms polar_gauss
#print axioms period_limit_of_finite_log

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
