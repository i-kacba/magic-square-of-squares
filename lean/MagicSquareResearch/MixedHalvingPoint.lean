import MagicSquareResearch.MixedHalvingTangent
import MagicSquareResearch.MixedCantorGeometry
import MagicSquareResearch.MixedKummerReal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! Halving a rational point of the mixed curve from its quartic square root. -/
namespace MagicSquareCenter.MixedHalvingPoint
open Polynomial MixedQuarticOrder MixedCantorLog
noncomputable section

private abbrev cp (z : K) := (Algebra.leftMulMatrix power.basis z).charpoly

private theorem cp_eval (z : K) (t : ℚ) :
    (cp z).eval t=Algebra.norm ℚ (algebraMap ℚ K t-z) := by
  rw [Algebra.norm_eq_matrix_det power.basis,map_sub,AlgHom.commutes,Matrix.eval_charpoly]
  rfl

private theorem norm_shift (t : ℚ) : Algebra.norm ℚ (algebraMap ℚ K t-theta)=quartic t := by
  have E : cp theta=MixedQuarticOrder.poly ℚ := by
    change (Algebra.leftMulMatrix power.basis power.gen).charpoly=_
    rw [charpoly_leftMulMatrix]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (poly_monic ℚ)
  rw [←cp_eval,E]
  exact poly_eval₂ _ _

private def L (s : ℚ) (r : K) := (X-C s)*cp r

private theorem paired {a s : ℚ} {r : K} (hs : s^2=a) (hr : r^2=algebraMap ℚ K a-theta)
    (t : ℚ) : (L s r).eval t*(L s r).eval (-t)=(a-t^2)*quartic (a-t^2) := by
  have E : (algebraMap ℚ K t-r)*(algebraMap ℚ K (-t)-r)=algebraMap ℚ K (a-t^2)-theta := by
    simp only [map_neg,map_sub,map_pow]
    linear_combination hr
  have P : (t-s)*(-t-s)=a-t^2 := by linear_combination hs
  simp only [L,eval_mul,eval_sub,eval_X,eval_C]
  rw [mul_mul_mul_comm,P,cp_eval,cp_eval,←map_mul,E,norm_shift]

private theorem linear_curve_eval (x : ℚ) : MixedCantorLog.curve.eval x=x*quartic x := by
  exact MixedCantorLog.curve_eval x

/-- Rational coefficients of the even and odd parts of the chosen quintic. -/
private theorem parts {M : ℚ[X]} (monic : M.Monic) (deg : M.natDegree=5) (a : ℚ) :
    ∃ A S : ℚ[X], A.natDegree≤2 ∧ S.natDegree=2 ∧
      ∀ t : ℚ, M.eval t=A.eval (a-t^2)+t*S.eval (a-t^2) := by
  let w : ℚ[X] := C a-X
  let A := C (M.coeff 0)+C (M.coeff 2)*w+C (M.coeff 4)*w^2
  let S := C (M.coeff 1)+C (M.coeff 3)*w+w^2
  have basis := M.as_sum_range_C_mul_X_pow' (n:=6) (by omega)
  have m5 : M.coeff 5=1 := deg ▸ monic.coeff_natDegree
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,m5,C_1,one_mul] at basis
  refine ⟨A,S,?_,?_,?_⟩
  · dsimp [A,w]; compute_degree
  · dsimp [S,w]; compute_degree!
  · intro t
    have H := congrArg (Polynomial.eval t) basis
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at H
    rw [H]
    simp only [A,S,w,eval_add,eval_mul,eval_sub,eval_C,eval_pow,eval_X]
    ring

private theorem factorization {a s : ℚ} {r : K} (hs : s^2=a)
    (hr : r^2=algebraMap ℚ K a-theta) :
    ∃ A S : ℚ[X], A.natDegree≤2 ∧ S.natDegree=2 ∧
      MixedCantorLog.curve-A^2=(X-C a)*S^2 := by
  have M : (L s r).Monic := (monic_X_sub_C _).mul (Matrix.charpoly_monic _)
  have d : (L s r).natDegree=5 := by
    rw [L,natDegree_mul (monic_X_sub_C _).ne_zero (Matrix.charpoly_monic _).ne_zero,
      natDegree_X_sub_C,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,power_dim]
  obtain ⟨A,S,da,ds,E⟩ := parts M d a
  refine ⟨A,S,da,ds,?_⟩
  let p := MixedCantorLog.curve-A^2-(X-C a)*S^2
  let q : ℚ[X] := C a-X^2
  have zero : p.comp q=0 := by
    apply Polynomial.funext
    intro t
    have H := paired hs hr t
    rw [E t,E (-t)] at H
    simp only [neg_sq] at H
    simp only [p,q,eval_comp,eval_sub,eval_pow,eval_mul,eval_X,eval_C,eval_zero,
      linear_curve_eval]
    linear_combination -H
  rcases comp_eq_zero_iff.mp zero with h|h
  · exact sub_eq_zero.mp h
  · have degQ : q.natDegree=2 := by dsimp [q]; compute_degree!
    rw [h.2,natDegree_C] at degQ
    contradiction

/-- For a linear chart a square of the *quartic* coordinate alone suffices.
The rational square root comes from the ordinate divided by the norm of r. -/
theorem linear_doubles {J : Type*} [AddCommGroup J] {cl : Chart → J}
    (H : CantorInterpretation cl) (out : Chart) (valid : Valid out)
    (a : ℚ) (u : out.u=X-C a) {r : K} (hr : r^2=algebraMap ℚ K a-theta) :
    ∃ B : Chart, Valid B ∧ cl out=2 • cl B := by
  obtain ⟨q,hq⟩ := valid.2.2.2.2
  have e := congrArg (Polynomial.eval a) hq
  rw [u] at e
  simp only [eval_sub,eval_pow,eval_mul,eval_X,eval_C,sub_self,zero_mul,linear_curve_eval] at e
  have y : (out.v.eval a)^2=a*quartic a := (sub_eq_zero.mp e).symm
  have D : (Algebra.norm ℚ r)^2=quartic a := by rw [←map_pow,hr,norm_shift]
  have nz : quartic a≠0 := by
    intro z
    have R : (MixedQuarticOrder.poly ℚ).IsRoot a := by
      change (MixedQuarticOrder.poly ℚ).eval a=0
      exact (poly_eval₂ _ _).trans z
    exact poly_irreducible.not_isRoot_of_natDegree_ne_one (by rw [poly_natDegree]; decide) R
  have rn : Algebra.norm ℚ r≠0 := by intro n; exact nz (by simp [←D,n])
  let s := out.v.eval a/Algebra.norm ℚ r
  have hs : s^2=a := by
    rw [show s^2=(out.v.eval a)^2/(Algebra.norm ℚ r)^2 from div_pow ..,y,D]
    exact mul_div_cancel_right₀ _ nz
  obtain ⟨A,S,da,ds,F⟩ := factorization hs hr
  have E := congrArg (Polynomial.eval a) F
  simp only [eval_sub,eval_pow,eval_mul,eval_X,eval_C,sub_self,zero_mul,linear_curve_eval] at E
  have signs : A.eval a=out.v.eval a ∨ A.eval a= -(out.v.eval a) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination -E-y
  rcases signs with same|opposite
  · apply MixedKummerHalving.doubles_of_halving H valid (c:=1) one_ne_zero (A:=A) (S:=S) (by omega) ds
    · simpa only [C_1,one_mul,u] using F
    · rw [u,dvd_iff_isRoot,IsRoot.def,eval_sub,same,sub_self]
  · apply MixedKummerHalving.doubles_of_halving H valid (c:=1) one_ne_zero (A:= -A) (S:=S)
      (by rw [natDegree_neg]; omega) ds
    · simpa only [C_1,one_mul,u,neg_sq] using F
    · rw [u,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_neg,opposite,neg_neg,sub_self]

/-- A trivial second Kummer class gives a half for any valid chart of
degree one in the concrete affine ideal class group. -/
theorem linear_chart_double {out : Chart} (valid : Valid out) (deg : out.u.natDegree=1)
    (sq : IsSquare (MixedKummerReal.mumfordValue out.u)) :
    ∃ B : Chart, Valid B ∧ MixedCantorGeometry.classOf out=2 • MixedCantorGeometry.classOf B := by
  let a := -(out.u.coeff 0)
  have U : out.u=X-C a := by
    simpa [a] using valid.1.eq_X_add_C deg
  obtain ⟨r,R⟩ := sq.exists_sq
  have E := R.symm.trans (MixedKummerReal.mumfordValue_eq_aeval _)
  rw [deg,pow_one,U,map_sub,aeval_X,aeval_C] at E
  exact linear_doubles MixedCantorGeometry.affine_cantor out valid a U
    (r:=r) (by linear_combination E)

#print axioms linear_chart_double

#print axioms linear_doubles
end
end MagicSquareCenter.MixedHalvingPoint
