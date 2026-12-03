import MagicSquareResearch.Edge01SelmerRankHalfGeometry
import MagicSquareResearch.Edge01SelmerRankPoint

/-! A rational quintic of root choices gives a half of a rational point. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Edge01SquareDisk Polynomial
noncomputable section

private theorem parts {M : ℚ[X]} (monic : M.Monic) (deg : M.natDegree=5) (a : ℚ) :
    ∃ A S : ℚ[X], S.natDegree=2 ∧
      ∀ t : ℚ, M.eval t=A.eval (a-t^2)+t*S.eval (a-t^2) := by
  let w : ℚ[X] := C a-X
  let A := C (M.coeff 0)+C (M.coeff 2)*w+C (M.coeff 4)*w^2
  let S := C (M.coeff 1)+C (M.coeff 3)*w+w^2
  have basis := M.as_sum_range_C_mul_X_pow' (n:=6) (by omega)
  have m5 : M.coeff 5=1 := deg ▸ monic.coeff_natDegree
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,m5,C_1,one_mul] at basis
  refine ⟨A,S,?_,?_⟩
  · dsimp [S,w]; compute_degree!
  · intro t
    have H := congrArg (Polynomial.eval t) basis
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at H
    rw [H]
    simp only [A,S,w,eval_add,eval_mul,eval_sub,eval_C,eval_pow,eval_X]
    ring

private theorem factorization {M : ℚ[X]} (monic : M.Monic) (deg : M.natDegree=5) (a : ℚ)
    (pair : ∀ t : ℚ, M.eval t*M.eval (-t)=(monicModel ℚ).eval (a-t^2)) :
    ∃ W S : ℚ[X], S.natDegree=2 ∧ monicModel ℚ-W^2=(X-C a)*S^2 := by
  obtain ⟨W,S,ds,E⟩ := parts monic deg a
  refine ⟨W,S,ds,?_⟩
  let p := monicModel ℚ-W^2-(X-C a)*S^2
  let q : ℚ[X] := C a-X^2
  have z : p.comp q=0 := by
    apply Polynomial.funext
    intro t
    have H := pair t
    rw [E t,E (-t)] at H
    simp only [neg_sq] at H
    simp only [p,q,eval_comp,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_zero]
    linear_combination -H
  rcases comp_eq_zero_iff.mp z with H|H
  · exact sub_eq_zero.mp H
  · have dq : q.natDegree=2 := by dsimp [q]; compute_degree!
    rw [H.2,natDegree_C] at dq
    contradiction

private theorem exact_factorization (x : ℚ) {W S : ℚ[X]}
    (H : monicModel ℚ-W^2=(X-C (4620*x))*S^2) (Sn : S≠0) :
    ∃ w s : ℚ[X], s≠0 ∧ curve-w^2=C ((4620:ℚ) ^ (-3 : ℤ))*(X-C x)*s^2 := by
  let c : ℚ := 4620
  let w := C (c^2)⁻¹*W.comp (C c*X)
  let s := S.comp (C c*X)
  have sn : s≠0 := by
    intro E
    rcases comp_eq_zero_iff.mp E with S0|P
    · exact Sn S0
    · have h := congrArg natDegree P.2
      have degree : (C c*X).natDegree=1 := by dsimp [c]; compute_degree!
      rw [degree,natDegree_C] at h
      omega
  refine ⟨w,s,sn,?_⟩
  apply Polynomial.funext
  intro t
  have P := congrArg (eval (c*t)) H
  simp only [eval_sub,eval_pow,eval_mul,eval_X,eval_C] at P
  rw [show (monicModel ℚ).eval (c*t)=c^4*curve.eval t from scaled_model t] at P
  simp only [w,s,eval_sub,eval_pow,eval_mul,eval_C,eval_comp,eval_X]
  dsimp [c] at P ⊢
  norm_num at P ⊢
  linear_combination P / (4620:ℚ)^4

/-- A rational root-choice polynomial of the monic model yields a
rational half on the exact affine ideal class group. -/
theorem linear_half_of_paired (A : Chart) (x : ℚ) (U : A.u=X-C x)
    {M : ℚ[X]} (mono : M.Monic) (deg : M.natDegree=5)
    (paired : ∀ t : ℚ, M.eval t*M.eval (-t)=(monicModel ℚ).eval (4620*x-t^2)) :
    ∃ B : Chart, 2 • chartClass B=chartClass A := by
  obtain ⟨W,S,sdeg,H⟩ := factorization mono deg (4620*x) paired
  have sn : S≠0 := by intro E; rw [E,natDegree_zero] at sdeg; contradiction
  obtain ⟨w,s,hs,F⟩ := exact_factorization x H sn
  have hW := congrArg (eval x) F
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X,sub_self,mul_zero,zero_mul] at hW
  obtain ⟨q,hq⟩ := A.valid
  have hV := congrArg (eval x) hq
  rw [U] at hV
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X,sub_self,zero_mul] at hV
  have sign : w.eval x=A.v.eval x ∨ w.eval x= -A.v.eval x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((sub_eq_zero.mp hW).symm.trans (sub_eq_zero.mp hV))
  rcases sign with same|opposite
  · apply chart_half_of_polynomial A (W:=w) (S:=s) (c:=(4620:ℚ) ^ (-3 : ℤ)) (by norm_num) hs
    · simpa only [U] using F
    · rw [U,dvd_iff_isRoot,IsRoot.def,eval_sub,same,sub_self]
  · apply chart_half_of_polynomial A (W:= -w) (S:=s) (c:=(4620:ℚ) ^ (-3 : ℤ)) (by norm_num) hs
    · simpa only [neg_sq,U] using F
    · rw [U,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_neg,opposite,neg_neg,sub_self]

#print axioms linear_half_of_paired

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
