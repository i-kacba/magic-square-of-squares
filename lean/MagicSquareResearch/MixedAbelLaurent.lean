import MagicSquareResearch.MixedAbelBoundary
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! A strictly small Laurent multiplier gives a vanishing boundary residue. -/
namespace MagicSquareCenter.MixedAbelBoundary
open Filter Topology
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

abbrev LaurentCoefficients := ℤ → Q₇

/-- Coefficient bound on a circle of real radius r. -/
def gaussBound (a : LaurentCoefficients) (r M : ℝ) : Prop := ∀ i, ‖a i‖≤M*r^(-i)

def convolution (a b : LaurentCoefficients) (k : ℤ) := ∑' i, a i*b (k-i)

private theorem weight {r : ℝ} (rp : 0<r) (k i : ℤ) : r^(-(k-i))=r^i*r^(-k) := by
  rw [←zpow_add₀ rp.ne']
  congr 1
  omega

theorem convolution_hasSum {a b : LaurentCoefficients} {r B : ℝ} (rp : 0<r)
    (tail : Tendsto (fun i => ‖a i‖*r^i) cofinite (𝓝 0)) (hb : gaussBound b r B) (k : ℤ) :
    HasSum (fun i => a i*b (k-i)) (convolution a b k) := by
  apply Summable.hasSum
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have term (i : ℤ) : ‖a i*b (k-i)‖≤(‖a i‖*r^i)*(B*r^(-k)) := by
    rw [norm_mul]
    calc
      _ ≤ ‖a i‖*(B*r^(-(k-i))) := mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
      _ = (‖a i‖*r^i)*(B*r^(-k)) := by rw [weight rp]; ring
  apply squeeze_zero (fun i => norm_nonneg _) term
  simpa only [zero_mul] using tail.mul_const (B*r^(-k))

theorem convolution_bound {a b : LaurentCoefficients} {r A B : ℝ} (rp : 0<r) (a₀ : 0≤A)
    (b₀ : 0≤B) (tail : Tendsto (fun i => ‖a i‖*r^i) cofinite (𝓝 0))
    (ha : gaussBound a r A) (hb : gaussBound b r B) : gaussBound (convolution a b) r (A*B) := by
  intro k
  have term (i : ℤ) : ‖a i*b (k-i)‖≤A*B*r^(-k) := by
    rw [norm_mul]
    calc
      _ ≤ (A*r^(-i))*(B*r^(-(k-i))) :=
        mul_le_mul (ha _) (hb _) (norm_nonneg _) (mul_nonneg a₀ (zpow_nonneg rp.le _))
      _ = A*B*(r^(-i)*r^(-(k-i))) := by ring
      _ = A*B*r^(-k) := by rw [←zpow_add₀ rp.ne',show -i+-(k-i) = -k by omega]
  have sums (s : Finset ℤ) : ‖∑ i ∈ s,a i*b (k-i)‖≤A*B*r^(-k) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,norm_zero]; positivity
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (Padic.nonarchimedean _ _).trans (max_le (term _) ih)
  exact le_of_tendsto (convolution_hasSum rp tail hb k).norm (Eventually.of_forall sums)

/-- Coefficients of successive products by the same small multiplier,
starting with an arbitrary bounded logarithmic differential. -/
def iterated (a b : LaurentCoefficients) : ℕ → LaurentCoefficients
  | 0 => b
  | n+1 => convolution a (iterated a b n)

private theorem negative_error {a b : LaurentCoefficients} {r B : ℝ}
    (rp : 0<r) (b₀ : 0≤B)
    (tail : Tendsto (fun i => ‖a i‖*r^i) cofinite (𝓝 0))
    (ha : gaussBound a r (1/2)) (hb : gaussBound b r B) :
    (∀ n : ℕ, Tendsto (fun j => iterated a b j (-((n:ℤ)+2))) atTop (𝓝 0)) ∧
    ∀ j n : ℕ, ‖iterated a b j (-((n:ℤ)+2))‖≤(B*r^2)*r^n := by
  have powers (j : ℕ) : gaussBound (iterated a b j) r (((1:ℝ)/2)^j*B) := by
    induction j with
    | zero => simpa [iterated] using hb
    | succ j ih =>
      have H := convolution_bound rp (by norm_num : (0:ℝ)≤1/2) (by positivity) tail ha ih
      simpa only [iterated,pow_succ',mul_assoc] using H
  have coeff (j n : ℕ) : ‖iterated a b j (-((n:ℤ)+2))‖≤
      ((1:ℝ)/2)^j*((B*r^2)*r^n) := by
    have H := powers j (-((n:ℤ)+2))
    rw [neg_neg,zpow_add₀ rp.ne',zpow_natCast,zpow_ofNat] at H
    convert H using 1; ring
  have point (n : ℕ) : Tendsto (fun j => iterated a b j (-((n:ℤ)+2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun j => coeff j n)
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)).mul_const ((B*r^2)*r^n)
  have uniform (j n : ℕ) : ‖iterated a b j (-((n:ℤ)+2))‖≤(B*r^2)*r^n := by
    exact (coeff j n).trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  exact ⟨point,uniform⟩

theorem boundary_geometric_error {a b : LaurentCoefficients} {r B : ℝ}
    (rp : 0<r) (rs : r<1) (b₀ : 0≤B)
    (tail : Tendsto (fun i => ‖a i‖*r^i) cofinite (𝓝 0))
    (ha : gaussBound a r (1/2)) (hb : gaussBound b r B)
    (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1) :
    Tendsto (fun j => boundary c (fun n => iterated a b j (-((n:ℤ)+2)))) atTop (𝓝 0) := by
  obtain ⟨point,uniform⟩ := negative_error rp b₀ tail ha hb
  simpa [boundary] using boundary_continuous c hc _ (fun _ => 0) rp.le rs uniform point

/-- On one disk, the residues of the finite rational logarithm times the
regular form converge to minus the sum of the signed primitive values.
The hypotheses describe coefficients of df/f and of the finite logarithms. -/
theorem finite_log_residue_limit {a b : LaurentCoefficients} {r B : ℝ}
    (rp : 0<r) (rs : r<1) (b₀ : 0≤B)
    (tail : Tendsto (fun i => ‖a i‖*r^i) cofinite (𝓝 0))
    (ha : gaussBound a r (1/2)) (hb : gaussBound b r B)
    (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1) (poles : List (ℤ × Q₇))
    (small : ∀ p ∈ poles, ‖p.2‖≤(1:ℝ)/7)
    (polar : ∀ n : ℕ, b (-((n:ℤ)+2))=MixedAbelResidue.moment poles (n+1))
    (L : ℕ → ℕ → Q₇) (deriv : ∀ j n : ℕ, -((n+1:ℕ):Q₇)*L j n=
      b (-((n:ℤ)+2))-iterated a b j (-((n:ℤ)+2))) :
    Tendsto (fun j => ∑' n, c n*L j n) atTop
      (𝓝 (-(poles.map (fun p => (p.1:Q₇)*MixedChabautyDisk.primitive c p.2)).sum)) := by
  obtain ⟨point,uniform⟩ := negative_error rp b₀ tail ha hb
  let g (j n : ℕ) := b (-((n:ℤ)+2))-iterated a b j (-((n:ℤ)+2))
  have bound (j n : ℕ) : ‖g j n‖≤(B*r^2)*r^n := by
    dsimp only [g]
    rw [sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg]
    exact max_le (by simpa only [iterated] using uniform 0 n) (uniform j n)
  have lim (n : ℕ) : Tendsto (fun j => g j n) atTop (𝓝 (MixedAbelResidue.moment poles (n+1))) := by
    simpa only [g,sub_zero,polar] using
      (tendsto_const_nhds (x:=b (-((n:ℤ)+2)))).sub (point n)
  have H := boundary_continuous c hc g (fun n => MixedAbelResidue.moment poles (n+1))
    rp.le rs bound lim
  rw [boundary_poles c hc poles small] at H
  have E (j : ℕ) : boundary c (g j)= -(∑' n, c n*L j n) := by
    simpa only [deriv,g] using integration_by_parts c (L j)
  simpa only [E,neg_neg] using H.neg

#print axioms finite_log_residue_limit
#print axioms convolution_hasSum
#print axioms boundary_geometric_error
end
end MagicSquareCenter.MixedAbelBoundary
