import MagicSquareResearch.Edge01SelmerRankHalfLinear
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! Reconstruction of the point halving polynomial from the three exact Kummer factors. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial IntermediateField
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped Classical
noncomputable section

def quadraticGenerator (n : ℕ) : QuadraticField n :=
  ⟨Real.sqrt (n:ℝ),IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

private theorem sqrt_annihilates (n : ℕ) :
    aeval (Real.sqrt (n:ℝ)) (X^2-C (n:ℚ))=0 := by
  simp [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem int_sqrt (n : ℕ) : IsIntegral ℚ (Real.sqrt (n:ℝ)) :=
  ⟨X^2-C (n:ℚ),monic_X_pow_sub_C _ (by decide),sqrt_annihilates n⟩

private abbrev basis (n : ℕ) : PowerBasis ℚ (QuadraticField n) :=
  IntermediateField.adjoin.powerBasis (int_sqrt n)

private theorem sqrt_minpoly (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) :
    minpoly ℚ (Real.sqrt (n:ℝ))=X^2-C (n:ℚ) := by
  apply (minpoly.eq_of_irreducible_of_monic _ (sqrt_annihilates n)
    (monic_X_pow_sub_C _ (by decide : 2≠0))).symm
  apply irreducible_of_degree_le_three_of_not_isRoot (by
    rw [natDegree_X_pow_sub_C]; decide)
  intro x H
  apply nsq
  exact (isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp (by simpa [IsRoot] using H)).symm⟩

private theorem basis_dim (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) : (basis n).dim=2 := by
  change (minpoly ℚ (Real.sqrt (n:ℝ))).natDegree=2
  rw [sqrt_minpoly n nsq,natDegree_X_pow_sub_C]

private def cp {n : ℕ} (a : QuadraticField n) : ℚ[X] :=
  (Algebra.leftMulMatrix (basis n).basis a).charpoly

private theorem cp_deg (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (a : QuadraticField n) :
    (cp a).natDegree=2 := by
  rw [cp,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,basis_dim n nsq]

private theorem cp_monic {n : ℕ} (a : QuadraticField n) : (cp a).Monic := Matrix.charpoly_monic _

private theorem cp_eval {n : ℕ} (a : QuadraticField n) (t : ℚ) :
    (cp a).eval t=Algebra.norm ℚ (algebraMap ℚ (QuadraticField n) t-a) := by
  rw [cp,Algebra.norm_eq_matrix_det (basis n).basis,map_sub,AlgHom.commutes,Matrix.eval_charpoly]
  rfl

private theorem cp_gen (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) :
    cp (quadraticGenerator n)=X^2-C (n:ℚ) := by
  change (Algebra.leftMulMatrix (basis n).basis (basis n).gen).charpoly=_
  rw [charpoly_leftMulMatrix]
  change minpoly ℚ (AdjoinSimple.gen ℚ (Real.sqrt (n:ℝ)))=_
  exact (IntermediateField.minpoly_gen ℚ (Real.sqrt (n:ℝ))).trans (sqrt_minpoly n nsq)

private theorem norm_shift (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l t : ℚ) (ln : l≠0) :
    Algebra.norm ℚ (algebraMap ℚ (QuadraticField n) t-
      algebraMap ℚ (QuadraticField n) l*quadraticGenerator n)=t^2-l^2*n := by
  let i := algebraMap ℚ (QuadraticField n)
  let : FiniteDimensional ℚ (QuadraticField n) := (basis n).finite
  change Algebra.norm ℚ (i t-i l*quadraticGenerator n)=_
  have E : i t-i l*quadraticGenerator n=i l*(i (t/l)-quadraticGenerator n) := by
    rw [mul_sub,←map_mul,mul_div_cancel₀ _ ln]
  rw [E,map_mul,Algebra.norm_algebraMap,(basis n).finrank,basis_dim n nsq,
    ←cp_eval,cp_gen n nsq]
  simp only [eval_sub,eval_pow,eval_X,eval_C]
  field_simp

/-- The basis used for characteristic polynomials in a quadratic Kummer factor. -/
abbrev quadraticPowerBasis (n : ℕ) : PowerBasis ℚ (QuadraticField n) := basis n

theorem quadraticPowerBasis_dim (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) :
    (quadraticPowerBasis n).dim=2 := basis_dim n nsq

theorem quadratic_branch_charpoly (n : ℕ) (nsq : ¬IsSquare (n:ℚ))
    (l : ℚ) (ln : l≠0) :
    (Algebra.leftMulMatrix (quadraticPowerBasis n).basis
      (algebraMap ℚ (QuadraticField n) l*quadraticGenerator n)).charpoly=X^2-C (l^2*n) := by
  apply Polynomial.funext
  intro t
  change (cp (algebraMap ℚ (QuadraticField n) l*quadraticGenerator n)).eval t=_
  rw [cp_eval,norm_shift n nsq l t ln]
  simp

private theorem point_pair_factor (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) {l z : ℚ} (ln : l≠0)
    {r : QuadraticField n} (hr : r^2=algebraMap ℚ (QuadraticField n) z-
      algebraMap ℚ (QuadraticField n) l*quadraticGenerator n) (t : ℚ) :
    (cp r).eval t*(cp r).eval (-t)=(z-t^2)^2-l^2*n := by
  have E : (algebraMap ℚ (QuadraticField n) t-r)*(algebraMap ℚ (QuadraticField n) (-t)-r)=
      algebraMap ℚ (QuadraticField n) (z-t^2)-
        algebraMap ℚ (QuadraticField n) l*quadraticGenerator n := by
    simp only [map_neg,map_sub,map_pow]
    linear_combination hr
  rw [cp_eval,cp_eval,←map_mul,E,norm_shift n nsq _ _ ln]

theorem squareClass_square {K : Type*} [Field K] {v : K}
    (hn : v≠0) (h : squareClass v hn=1) : IsSquare v := by
  obtain ⟨s,hs⟩ := (QuotientGroup.eq_one_iff _).mp h
  change s^2=Units.mk0 v hn at hs
  exact (isSquare_iff_exists_sq _).mpr ⟨(s:K),by
    simpa only [Units.val_pow_eq_pow_val,Units.val_mk0] using
      (congrArg (fun w : Kˣ => (w:K)) hs).symm⟩

private theorem linear_root {K : Type*} [Field K] [Algebra ℚ K] (θ : K)
    (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0)
    {A : Chart} {x : ℚ} (U : A.u=X-C x)
    (h : branchKummer θ root (chartClass A)=0) :
    IsSquare (algebraMap ℚ K (4620*x)-θ) := by
  let z := algebraMap ℚ K (4620*x)
  by_cases E : θ=z
  · rw [E]
    exact ⟨0,by simp [z]⟩
  have H := branchKummer_on_chart θ root A
  rw [h] at H
  obtain ⟨s,hs⟩ := (squareClass_square _ H.symm).exists_sq
  rw [chart_kummer_linear θ x A U,if_neg E] at hs
  exact (isSquare_iff_exists_sq _).mpr ⟨s,hs⟩

private theorem generator_sq (n : ℕ) : quadraticGenerator n^2=(n:QuadraticField n) := by
  apply Subtype.ext
  exact Real.sq_sqrt (Nat.cast_nonneg n)

private theorem mapped_model (K : Type*) [Field K] [Algebra ℚ K] :
    (monicModel ℚ).map (algebraMap ℚ K)=monicModel K := by
  simp [monicModel,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]

private theorem nonsquares : ¬IsSquare (105:ℚ) ∧ ¬IsSquare (385:ℚ) := by decide +kernel

/-- All rational point charts in the exact class group satisfy the
reverse implication of the halving criterion. A vanishing raw value at a
branch root supplies the root zero in the reconstruction polynomial. -/
theorem linear_chart_half (A : Chart) (d : A.u.natDegree=1)
    (h : etaleEvaluation (chartClass A)=0) :
    ∃ B : Chart, 2 • chartClass B=chartClass A := by
  let x := -(A.u.coeff 0)
  have U : A.u=X-C x := by simpa [x] using A.monic.eq_X_add_C d
  let z := 4620*x
  let θ₁ := (462:QuadraticField 105)*quadraticGenerator 105
  let θ₂ := (240:QuadraticField 385)*quadraticGenerator 385
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun k : EtaleSquareClasses => k.2.1) h
  have h₂ := congrArg (fun k : EtaleSquareClasses => k.2.2) h
  have root₀ : ((monicModel ℚ).map (algebraMap ℚ ℚ)).eval 0=0 := by
    rw [mapped_model]
    simp [monicModel]
  have root₁ : ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 105))).eval θ₁=0 := by
    rw [mapped_model]
    simp [θ₁,monicModel,mul_pow,generator_sq]
  have root₂ : ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 385))).eval θ₂=0 := by
    rw [mapped_model]
    simp [θ₂,monicModel,mul_pow,generator_sq]
  have R₀ : IsSquare z := by
    have H := linear_root (0:ℚ) root₀ U h₀
    simpa [z] using H
  have R₁ : IsSquare (algebraMap ℚ (QuadraticField 105) z-θ₁) := linear_root θ₁ root₁ U h₁
  have R₂ : IsSquare (algebraMap ℚ (QuadraticField 385) z-θ₂) := linear_root θ₂ root₂ U h₂
  obtain ⟨s,hs⟩ := R₀.exists_sq
  obtain ⟨r₁,hr₁⟩ := R₁.exists_sq
  obtain ⟨r₂,hr₂⟩ := R₂.exists_sq
  let M := (X-C s)*cp r₁*cp r₂
  have Mm : M.Monic := ((monic_X_sub_C _).mul (cp_monic r₁)).mul (cp_monic r₂)
  have Md : M.natDegree=5 := by
    dsimp [M]
    rw [natDegree_mul ((monic_X_sub_C _).mul (cp_monic r₁)).ne_zero (cp_monic r₂).ne_zero,
      natDegree_mul (monic_X_sub_C _).ne_zero (cp_monic r₁).ne_zero,natDegree_X_sub_C,
      cp_deg _ nonsquares.1,cp_deg _ nonsquares.2]
  apply linear_half_of_paired A x U Mm Md
  intro t
  have I : (t-s)*(-t-s)=z-t^2 := by linear_combination -hs
  have J := point_pair_factor 105 nonsquares.1 (by norm_num : (462:ℚ)≠0) (by simpa only [θ₁,map_ofNat] using hr₁.symm) t
  have K := point_pair_factor 385 nonsquares.2 (by norm_num : (240:ℚ)≠0) (by simpa only [θ₂,map_ofNat] using hr₂.symm) t
  simp only [M,monicModel,eval_mul,eval_sub,eval_C,eval_X,eval_pow]
  change _ = (z-t^2)*((z-t^2)^2-(462:ℚ)^2*105)*((z-t^2)^2-(240:ℚ)^2*385)
  norm_num at J K ⊢
  rw [←J,←K,←I]
  ring

/-- The rational Weierstrass chart at zero has nontrivial Kummer value.
The first quadratic factor has a negative value in the chosen real embedding. -/
theorem branch_zero_not_kernel (A : Chart) (U : A.u=(X:ℚ[X])) :
    etaleEvaluation (chartClass A)≠0 := by
  intro h
  let θ := (462:QuadraticField 105)*quadraticGenerator 105
  have root : ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 105))).eval θ=0 := by
    rw [mapped_model]
    simp [θ,monicModel,mul_pow,generator_sq]
  have h₁ := congrArg (fun k : EtaleSquareClasses => k.2.1) h
  have Z : A.u=X-C (0:ℚ) := by simpa using U
  have H := linear_root θ root Z h₁
  have S : IsSquare (-θ) := by simpa using H
  obtain ⟨r,hr⟩ := S.exists_sq
  have RealEq := congrArg (fun v : QuadraticField 105 => (v:ℝ)) hr
  change -(462*Real.sqrt 105)=((r:ℝ)^2) at RealEq
  have neg : -(462*Real.sqrt 105)<0 := neg_lt_zero.mpr (by positivity)
  rw [RealEq] at neg
  exact (not_lt_of_ge (sq_nonneg _)) neg

#print axioms quadratic_branch_charpoly
#print axioms branch_zero_not_kernel
#print axioms linear_chart_half

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
