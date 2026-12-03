import MagicSquareResearch.Edge01AbelPreparedCharts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exterior coefficients and Gauss bounds for the actual normalized fractions. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Filter Topology
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → O)
    {M : ℝ} (pos : 0≤M) (bound : ∀ i∈s, ‖f i‖≤M) : ‖∑ i∈s,f i‖≤M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (bound j (Finset.mem_insert_self ..))
      (ih (fun i hi => bound i (Finset.mem_insert_of_mem hi))))

private theorem inverse_decay (V : Series) {ρ : ℝ} (pos : 0≤ρ)
    (bound : ∀ n, ‖V.coeff n‖≤ρ^n) : ∀ n, ‖(V.invOfUnit 1).coeff n‖≤ρ^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with z
    · simp [z]
    · simp only [inv_one,Units.val_one,neg_one_mul,norm_neg]
      apply sum_bound _ _ (pow_nonneg pos n)
      intro i hi
      have ei : i.1+i.2=n := by simpa using hi
      split_ifs with lt
      · rw [norm_mul,←ei,pow_add]
        exact mul_le_mul (bound _) (ih _ lt) (norm_nonneg _) (pow_nonneg pos _)
      · simpa using pow_nonneg pos n

private theorem weak_coefficient {P : O[X]} (D : P.IsDistinguishedAt (IsLocalRing.maximalIdeal O))
    {i : ℕ} (hi : i<P.natDegree) : ‖P.coeff i‖≤(1:ℝ)/43 := by
  have sm : ‖P.coeff i‖<1 := by
    simpa only [IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits] using D.mem hi
  have H := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (P.coeff i) 0).mp
    (by simpa using sm)
  norm_num at H ⊢
  exact H

theorem prepared_inverse (b : Series) (nonzero : b.map (IsLocalRing.residue O)≠0) :
    ∃ (P : O[X]) (u : Seriesˣ) (v : Series) (ρ : ℝ),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ b=(P:Series)*(u:Series) ∧
      (P.reverse:Series)*v=1 ∧ 0<ρ ∧ ρ<1 ∧ ∀ n, ‖v.coeff n‖≤ρ^n := by
  obtain ⟨P,U,D⟩ := PowerSeries.exists_isWeierstrassFactorization nonzero
  obtain ⟨u,hu⟩ := D.isUnit
  let V : Series := P.reverse
  let ρ := ((1:ℝ)/43)^(((P.natDegree+1:ℕ):ℝ)⁻¹)
  have rp : 0<ρ := Real.rpow_pos_of_pos (by norm_num) _
  have rs : ρ<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have root : ρ^(P.natDegree+1)=(1:ℝ)/43 :=
    Real.rpow_inv_natCast_pow (by norm_num) (Nat.succ_ne_zero _)
  have one : V.constantCoeff=(1:Seriesˣ).val.constantCoeff := by
    simp [V,Polynomial.constantCoeff_coe,D.isDistinguishedAt.monic.leadingCoeff]
  have C : V.constantCoeff=(1:Oˣ) := by simpa using one
  refine ⟨P,u,V.invOfUnit 1,ρ,D.isDistinguishedAt,hu ▸ D.eq_mul,
    PowerSeries.mul_invOfUnit _ _ C,rp,rs,inverse_decay V rp.le ?_⟩
  intro n
  change ‖PowerSeries.coeff n (P.reverse:Series)‖≤ρ^n
  rw [Polynomial.coeff_coe]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [D.isDistinguishedAt.monic.leadingCoeff]
  by_cases le : n≤P.natDegree
  · rw [coeff_reverse,revAt_le le]
    exact (weak_coefficient D.isDistinguishedAt (by omega)).trans
      (root ▸ pow_le_pow_of_le_one rp.le rs.le (Nat.le_succ_of_le le))
  · rw [coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt (lt_of_not_ge le)),norm_zero]
    exact pow_nonneg rp.le _

def quotientCoeff (d : ℕ) (f v : Series) (k : ℤ) : K :=
  ∑' n : ℕ, (f.coeff (n+(k+d).toNat):K)*(v.coeff (n+(-(k+d)).toNat):K)

def gaussBound (a : ℤ → K) (R M : ℝ) : Prop := ∀ j, ‖a j‖≤M*R^(-j)

private theorem quotient_bound (d : ℕ) (f v : Series) {ρ : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/43) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (k : ℤ) :
    ‖quotientCoeff d f v k‖≤((1:ℝ)/43)*ρ^(-(k+d)).toNat := by
  let A := (k+d).toNat
  let B := (-(k+d)).toNat
  let t (n : ℕ) : K := (f.coeff (n+A):K)*(v.coeff (n+B):K)
  let M := ((1:ℝ)/43)*ρ^B
  have pos : 0≤M := by dsimp [M]; positivity
  have bound (n : ℕ) : ‖t n‖≤M*ρ^n := by
    change ‖(f.coeff (n+A):K)*(v.coeff (n+B):K)‖≤_
    rw [norm_mul,←PadicInt.norm_def,←PadicInt.norm_def]
    calc
      _ ≤ ((1:ℝ)/43)*ρ^(n+B) :=
        mul_le_mul (small _) (decay _) (norm_nonneg _) (by norm_num)
      _ = M*ρ^n := by dsimp [M]; rw [pow_add]; ring
  have S := ((summable_geometric_of_lt_one rp.le rs).mul_left M).of_norm_bounded bound
  have finite (s : Finset ℕ) : ‖∑ n∈s,t n‖≤M := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert n s h ih =>
      rw [Finset.sum_insert h]
      exact (Padic.nonarchimedean _ _).trans (max_le
        ((bound n).trans (mul_le_of_le_one_right pos (pow_le_one₀ rp.le rs.le))) ih)
  exact le_of_tendsto S.hasSum.norm (Eventually.of_forall finite)

private theorem abs_shift_tendsto (d : ℕ) : Tendsto (fun k : ℤ => (k+d).natAbs) cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  rw [eventually_cofinite]
  apply (Set.finite_Icc (-(n:ℤ)-(d:ℤ)) ((n:ℤ)-(d:ℤ))).subset
  intro i hi
  change ¬ (n≤(i+d).natAbs) at hi
  exact Set.mem_Icc.mpr ⟨by omega,by omega⟩

private theorem choose_radius (d : ℕ) {ρ lower : ℝ} (hp : 0<ρ) (hr : ρ<1) (hl : lower<1) :
    ∃ R : ℝ, ρ<R ∧ lower<R ∧ R<1 ∧ 1/2≤R^d := by
  let r := ((1:ℝ)/2)^(((d+1:ℕ):ℝ)⁻¹)
  have rp : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have r₁ : r<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have D : r^(d+1)=1/2 := Real.rpow_inv_natCast_pow (by norm_num) (Nat.succ_ne_zero _)
  let q := max (max ρ lower) r
  let R := (1+q)/2
  have q₁ : q<1 := max_lt (max_lt hr hl) r₁
  have qR : q<R := by simp only [R]; linarith
  have R₁ : R<1 := by simp only [R]; linarith
  have rR := (le_max_right (max ρ lower) r).trans qR.le
  exact ⟨R,((le_max_left ρ lower).trans (le_max_left ..)).trans_lt qR,
    ((le_max_right ρ lower).trans (le_max_left ..)).trans_lt qR,R₁,
    (D ▸ pow_le_pow_of_le_one rp.le r₁.le (Nat.le_succ d)).trans
      (pow_le_pow_left₀ rp.le rR d)⟩

/-- The factor 43 in the numerator dominates the fixed order of the
denominator by choosing the circle sufficiently close to radius one. -/
theorem quotient_circle (d : ℕ) (f v : Series) {ρ lower : ℝ} (rp : 0<ρ) (rs : ρ<1)
    (small : ∀ n, ‖f.coeff n‖≤(1:ℝ)/43) (decay : ∀ n, ‖v.coeff n‖≤ρ^n) (low : lower<1) :
    ∃ R : ℝ, 0<R ∧ lower<R ∧ ρ<R ∧ R<1 ∧ gaussBound (quotientCoeff d f v) R (1/2) ∧
      Tendsto (fun k : ℤ => ‖quotientCoeff d f v k‖*R^k) cofinite (𝓝 0) := by
  obtain ⟨R,rR,lo,hi,Rd⟩ := choose_radius d rp rs low
  have R0 := rp.trans rR
  let c := max R (ρ/R)
  have c0 : 0≤c := R0.le.trans (le_max_left ..)
  have c1 : c<1 := max_lt hi ((div_lt_one R0).mpr rR)
  have main (l : ℤ) : ρ^(-l).toNat*R^l≤c^l.natAbs := by
    cases l with
    | ofNat n =>
      change ρ^(-(n:ℤ)).toNat*R^(n:ℤ)≤c^(n:ℤ).natAbs
      rw [Int.toNat_of_nonpos (by omega),pow_zero,one_mul,zpow_natCast,Int.natAbs_natCast]
      exact pow_le_pow_left₀ R0.le (le_max_left ..) n
    | negSucc n =>
      change ρ^(-(-((n+1:ℕ):ℤ))).toNat*R^(-((n+1:ℕ):ℤ))≤c^(-((n+1:ℕ):ℤ)).natAbs
      rw [neg_neg,Int.toNat_natCast,zpow_neg,zpow_natCast,Int.natAbs_neg,Int.natAbs_natCast,←div_eq_mul_inv,←div_pow]
      exact pow_le_pow_left₀ (by positivity) (le_max_right ..) _
  have weighted (k : ℤ) : ‖quotientCoeff d f v k‖*R^k≤(1/2)*c^(k+d).natAbs := by
    have scale : (1:ℝ)/43/R^d≤1/2 := by
      apply (div_le_iff₀ (pow_pos R0 _)).mpr
      linarith
    have zpow : R^k=R^(k+(d:ℤ))/R^d := by
      rw [zpow_add₀ R0.ne',zpow_natCast,mul_div_cancel_right₀ _ (pow_ne_zero _ R0.ne')]
    calc
      _ ≤ (((1:ℝ)/43)*ρ^(-(k+d)).toNat)*R^k :=
        mul_le_mul_of_nonneg_right (quotient_bound d f v rp rs small decay k) (zpow_nonneg R0.le _)
      _ = ((1:ℝ)/43/R^d)*(ρ^(-(k+d)).toNat*R^(k+d)) := by rw [zpow]; ring
      _ ≤ _ := mul_le_mul scale (main (k+d)) (by positivity) (by positivity)
  refine ⟨R,R0,lo,rR,hi,?_,?_⟩
  · intro i
    rw [zpow_neg,←div_eq_mul_inv,le_div_iff₀ (zpow_pos R0 i)]
    exact (weighted i).trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ c0 c1.le))
  · apply squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (zpow_nonneg R0.le _)) weighted
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp (abs_shift_tendsto d)).const_mul (1/2:ℝ)

/-- A rational increment with an exterior expansion on an interior circle. -/
structure AnnularFraction (g : DiskField43) (lower : ℝ) where
  denom : O[X]
  numerator : Series
  reverseInverse : Series
  radius : ℝ
  distinguished : denom.IsDistinguishedAt (IsLocalRing.maximalIdeal O)
  function_eq : (g-1)*embedSeries (denom:Series)=embedSeries numerator
  reverse_inverse : (denom.reverse:Series)*reverseInverse=1
  inverse_decay : ∃ ρ : ℝ, 0≤ρ ∧ ρ<radius ∧ ∀ n, ‖reverseInverse.coeff n‖≤ρ^n
  radius_pos : 0<radius
  surrounds : lower<radius
  radius_lt_one : radius<1
  small : gaussBound (quotientCoeff denom.natDegree numerator reverseInverse) radius (1/2)
  tail : Tendsto (fun k : ℤ => ‖quotientCoeff denom.natDegree numerator reverseInverse k‖*radius^k)
    cofinite (𝓝 0)

/-- The polynomial denominator and its exterior inverse describe the
small increment of this particular normalized principal function. -/
theorem prepared_annular_fraction {g : DiskField43} (A : PreparedDisk g) {lower : ℝ} (low : lower<1) :
    Nonempty (AnnularFraction g lower) := by
  obtain ⟨P,u,v,ρ,hP,eq,iv,rp,rs,decay⟩ := prepared_inverse A.denom A.denominator_nonzero
  let F := uniformizer43*(A.dividedNumerator*(↑u⁻¹:Series))
  have small (i : ℕ) : ‖F.coeff i‖≤(1:ℝ)/43 := by
    change ‖PowerSeries.coeff i (PowerSeries.C (43:O)*_)‖≤_
    rw [PowerSeries.coeff_C_mul,norm_mul,show ‖(43:O)‖=(1:ℝ)/43 from
      by simpa [one_div] using PadicInt.norm_p (p:=43)]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  obtain ⟨R,R0,lo,rR,hi,bound,tail⟩ := quotient_circle P.natDegree F v rp rs small decay low
  refine ⟨⟨P,F,v,R,hP,?_,iv,⟨ρ,rp.le,rR,decay⟩,R0,lo,hi,bound,tail⟩⟩
  have E := congrArg (fun x : DiskField43 => x*embedSeries (↑u⁻¹:Series)) A.identity
  rw [eq,map_mul,mul_assoc,mul_assoc (embedSeries (P:Series)),←map_mul,
    Units.mul_inv,map_one,mul_one,←map_mul] at E
  simpa only [F,mul_assoc] using E

#print axioms prepared_annular_fraction

/-- Both exterior coefficient bounds pertain to the same scaled rational
function, with each circle chosen above the requested inner radius. -/
theorem principal_annular_fractions (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K))
    (rr : reduce43 r=1) (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {lower : ℝ} (low : lower<1) :
    ∃ (c : Kˣ) (z : Affine),
      let den := A.denominator x m k
      (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den ∧
      Nonempty (AnnularFraction (normalizedDisk A.ordinary.finiteDisk z den c) lower) ∧
      Nonempty (AnnularFraction (normalizedDisk A.branch.finiteDisk z den c) lower) := by
  obtain ⟨c,z,repr,⟨P⟩,⟨Q⟩⟩ := prepared_principal_disks A h yn rx sy rr rs rel
  exact ⟨c,z,repr,prepared_annular_fraction P low,prepared_annular_fraction Q low⟩

#print axioms principal_annular_fractions

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
