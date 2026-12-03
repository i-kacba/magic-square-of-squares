import MagicSquareResearch.Edge01SelmerImageGood
import Mathlib.Analysis.Polynomial.Order

/-! Regularized signs of the real Edge01 evaluation at the five ordered
branch points. The proof applies to chart polynomials of arbitrary degree. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

open Polynomial UniqueFactorizationMonoid Edge01Abel Edge01SelmerRank
open Edge01SelmerImage (eval_derivative)
noncomputable section

abbrev big : ℝ := 462*Real.sqrt 105
abbrev small : ℝ := 240*Real.sqrt 385

def roots : Fin 5 → ℝ := ![-big,-small,0,small,big]

structure Allowed (v : Fin 5 → ℝ) : Prop where
  nonzero : ∀ i, v i≠0
  least : 0<v 0
  lower : 0<v 1 ↔ 0<v 2
  upper : 0<v 3 ↔ 0<v 4

private theorem product_pos_iff {a b : ℝ} (an : a≠0) (bn : b≠0) :
    0<a*b ↔ (0<a ↔ 0<b) := by
  rcases lt_or_gt_of_ne an with ha|ha <;>
    rcases lt_or_gt_of_ne bn with hb|hb
  · simp [ha.not_gt,hb.not_gt,mul_pos_of_neg_of_neg ha hb]
  · simp [ha.not_gt,hb,(mul_neg_of_neg_of_pos ha hb).not_gt]
  · simp [ha,hb.not_gt,(mul_neg_of_pos_of_neg ha hb).not_gt]
  · simp [ha,hb,mul_pos ha hb]

theorem Allowed.mul {u v : Fin 5 → ℝ} (U : Allowed u) (V : Allowed v) :
    Allowed (fun i => u i*v i) := by
  refine ⟨fun i => mul_ne_zero (U.nonzero i) (V.nonzero i),mul_pos U.least V.least,?_,?_⟩
  · rw [product_pos_iff (U.nonzero 1) (V.nonzero 1),
      product_pos_iff (U.nonzero 2) (V.nonzero 2),U.lower,V.lower]
  · rw [product_pos_iff (U.nonzero 3) (V.nonzero 3),
      product_pos_iff (U.nonzero 4) (V.nonzero 4),U.upper,V.upper]

private theorem big_sq : big^2=(22411620:ℝ) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤105)]
  norm_num

private theorem small_sq : small^2=(22176000:ℝ) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤385)]
  norm_num

private theorem small_pos : 0<small := mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

private theorem small_lt_big : small<big := by
  by_contra! h
  have H := pow_le_pow_left₀ (show 0≤big from mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h 2
  rw [big_sq,small_sq] at H
  norm_num at H

private theorem F_eval (x : ℝ) : (monicModel ℝ).eval x=x*(x^2-big^2)*(x^2-small^2) := by
  rw [big_sq,small_sq]
  norm_num [monicModel,eval_mul,eval_sub,eval_pow,eval_X,eval_C]

private theorem derivative_big {x : ℝ} (h : x^2=big^2) :
    0<(monicModel ℝ).derivative.eval x := by
  rw [big_sq] at h
  rw [eval_derivative]
  unfold Edge01SelmerImage.slope Edge01SelmerImage.a Edge01SelmerImage.b
  rw [show x^4=(x^2)^2 by ring,h]
  norm_num

private theorem derivative_small {x : ℝ} (h : x^2=small^2) :
    (monicModel ℝ).derivative.eval x<0 := by
  rw [small_sq] at h
  rw [eval_derivative]
  unfold Edge01SelmerImage.slope Edge01SelmerImage.a Edge01SelmerImage.b
  rw [show x^4=(x^2)^2 by ring,h]
  norm_num

private theorem derivative_zero : 0<(monicModel ℝ).derivative.eval 0 := by
  norm_num [eval_derivative,Edge01SelmerImage.slope,Edge01SelmerImage.a,Edge01SelmerImage.b]

private theorem sq_gap_neg {x y : ℝ} (lo : -y<x) (hi : x<y) : x^2-y^2<0 := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

private theorem sq_gap_pos_left {x y : ℝ} (yp : 0<y) (h : x< -y) : 0<x^2-y^2 := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private theorem sq_gap_pos_right {x y : ℝ} (yp : 0<y) (h : y<x) : 0<x^2-y^2 := by
  rw [show x^2-y^2=(x-y)*(x+y) by ring]
  exact mul_pos (by linarith) (by linarith)

/-- Exclude the three open intervals where the monic quintic is negative. -/
private theorem allowed_abscissa {x : ℝ} (H : 0≤(monicModel ℝ).eval x) :
    -big≤x ∧ (-small<x ↔ 0≤x) ∧ (small<x ↔ big≤x) := by
  have sp := small_pos
  have sb := small_lt_big
  have bp := sp.trans sb
  rw [F_eval] at H
  have least : -big≤x := by
    by_contra! h
    have X : x<0 := by linarith
    have A := sq_gap_pos_left bp h
    have B : 0<x^2-small^2 := sq_gap_pos_left sp (by linarith)
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos X A) B).not_ge H
  refine ⟨least,⟨?_,by intro h; linarith⟩,⟨?_,by intro h; linarith⟩⟩
  · intro l
    by_contra! u
    have A : x^2-big^2<0 := sq_gap_neg (by linarith) (by linarith)
    have B : x^2-small^2<0 := sq_gap_neg l (by linarith)
    exact (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg u A) B).not_ge H
  · intro l
    by_contra! u
    have A : x^2-big^2<0 := sq_gap_neg (by linarith) u
    have B := sq_gap_pos_right sp l
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sp.trans l) A) B).not_ge H

private def linearValue (θ x : ℝ) : ℝ :=
  if θ=x then ((monicModel ℝ).derivative.eval θ)⁻¹ else x-θ

private theorem kummer_linear (θ x : ℝ) :
    kummerBranchValue (monicModel ℝ) θ (X-C x)=linearValue θ x := by
  by_cases h : θ=x
  · subst x
    have T : taylor θ (X-C θ)=X := by simp
    simp [linearValue,kummerBranchValue,branchValue,signedHead,T,trailingCoeff]
  · rw [linearValue,if_neg h,kummerBranchValue_of_eval_ne_zero _ _ (monic_X_sub_C x)]
    · simp [eval_sub]
    · simpa [eval_sub] using sub_ne_zero.mpr h

private theorem linear_nonzero {θ : ℝ} (h : (monicModel ℝ).derivative.eval θ≠0) (x : ℝ) :
    linearValue θ x≠0 := by
  unfold linearValue
  split_ifs with H
  · exact inv_ne_zero h
  · exact sub_ne_zero.mpr (Ne.symm H)

private theorem linear_pos_of_derivative_pos {θ x : ℝ}
    (h : 0<(monicModel ℝ).derivative.eval θ) : 0<linearValue θ x ↔ θ≤x := by
  unfold linearValue
  split_ifs with H
  · simpa [H] using (inv_pos.mpr h)
  · rw [sub_pos]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h H⟩

private theorem linear_pos_of_derivative_neg {θ x : ℝ}
    (h : (monicModel ℝ).derivative.eval θ<0) : 0<linearValue θ x ↔ θ<x := by
  unfold linearValue
  split_ifs with H
  · subst x
    have Y : ((monicModel ℝ).derivative.eval θ)⁻¹<0 := inv_lt_zero.mpr h
    simp [Y.not_gt]
  · exact sub_pos

private theorem linear_allowed {x : ℝ} (H : 0≤(monicModel ℝ).eval x) :
    Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) (X-C x)) := by
  have A : 0<(monicModel ℝ).derivative.eval (-big) := derivative_big (by ring)
  have B : (monicModel ℝ).derivative.eval (-small)<0 := derivative_small (by ring)
  have C₁ := derivative_zero
  have D : (monicModel ℝ).derivative.eval small<0 := derivative_small rfl
  have E : 0<(monicModel ℝ).derivative.eval big := derivative_big rfl
  obtain ⟨least,lower,upper⟩ := allowed_abscissa H
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [kummer_linear]
    apply linear_nonzero
    fin_cases i <;> simp [roots,A.ne',B.ne,C₁.ne',D.ne,E.ne']
  · simpa [roots,kummer_linear,linear_pos_of_derivative_pos A] using least
  · simpa [roots,kummer_linear,linear_pos_of_derivative_neg B,
      linear_pos_of_derivative_pos C₁] using lower
  · simpa [roots,kummer_linear,linear_pos_of_derivative_neg D,
      linear_pos_of_derivative_pos E] using upper

private theorem factor_allowed {p q : ℝ[X]} (I : Irreducible p) (M : p.Monic)
    (divides : p ∣ monicModel ℝ-q^2) :
    Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) p) := by
  by_cases E : ∃ x : ℝ, p.eval x=0
  · obtain ⟨x,hx⟩ := E
    have eq : p=X-C x := eq_of_monic_of_associated M (monic_X_sub_C x)
      ((irreducible_X_sub_C x).associated_of_dvd I (dvd_iff_isRoot.mpr hx)).symm
    obtain ⟨r,H⟩ := divides
    have P := congrArg (eval x) H
    simp only [eval_sub,eval_mul,eval_pow,hx,zero_mul] at P
    rw [eq]
    exact linear_allowed ((sub_eq_zero.mp P).symm ▸ sq_nonneg (q.eval x))
  · have positive (i : Fin 5) : 0<kummerBranchValue (monicModel ℝ) (roots i) p := by
      rw [kummerBranchValue_of_eval_ne_zero _ _ M (fun h => E ⟨_,h⟩)]
      have lead : 0≤p.leadingCoeff := M.leadingCoeff.symm ▸ zero_le_one
      simpa only [Int.cast_negOnePow_natCast] using
        (zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
          (x:=roots i) (by intro x hx; exact (E ⟨x,IsRoot.def.mp hx⟩).elim) lead)
    exact ⟨fun i => (positive i).ne',positive 0,iff_of_true (positive 1) (positive 2),
      iff_of_true (positive 3) (positive 4)⟩

private theorem kummer_C (θ c : ℝ) (n : c≠0) :
    kummerBranchValue (monicModel ℝ) θ (C c)=1 := by
  simp [kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,n]

private theorem allowed_one : Allowed (fun _ => (1:ℝ)) :=
  ⟨fun _ => one_ne_zero,zero_lt_one,Iff.rfl,Iff.rfl⟩

/-- The regularized real signs for every nonzero abscissa polynomial
dividing the model minus an ordinate square. -/
theorem polynomial_allowed {u q : ℝ[X]} (un : u≠0)
    (divides : u ∣ monicModel ℝ-q^2) :
    Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) u) := by
  classical
  let factors := normalizedFactors u
  have eq : C u.leadingCoeff*factors.prod=u := leadingCoeff_mul_prod_normalizedFactors u
  have each (p : ℝ[X]) (hp : p∈factors) :
      p≠0 ∧ Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) p) := by
    obtain ⟨I,M,D⟩ := (Polynomial.mem_normalizedFactors_iff un).mp hp
    exact ⟨I.ne_zero,factor_allowed I M (D.trans divides)⟩
  have all (s : Multiset ℝ[X])
      (H : ∀ p ∈ s, p≠0 ∧ Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) p)) :
      s.prod≠0 ∧ Allowed (fun i => kummerBranchValue (monicModel ℝ) (roots i) s.prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero]
      refine ⟨one_ne_zero,?_⟩
      simpa only [←C_1,kummer_C _ _ one_ne_zero] using allowed_one
    | cons p s ih =>
      obtain ⟨pn,P⟩ := H p (Multiset.mem_cons_self _ _)
      obtain ⟨sn,S⟩ := ih (fun r hr => H r (Multiset.mem_cons_of_mem hr))
      rw [Multiset.prod_cons]
      refine ⟨mul_ne_zero pn sn,?_⟩
      simpa only [kummerBranchValue_mul _ _ pn sn] using P.mul S
  obtain ⟨pn,P⟩ := all factors each
  have cn := leadingCoeff_ne_zero.mpr un
  rw [←eq]
  simpa only [kummerBranchValue_mul _ _ (C_ne_zero.mpr cn) pn,kummer_C _ _ cn,one_mul] using P

#print axioms linear_allowed
#print axioms polynomial_allowed
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

