import MagicSquareResearch.Edge01SelmerImageMumford
import MagicSquareResearch.Edge01SelmerRankHalfField
import MagicSquareResearch.MixedKummerNorm
import Mathlib.LinearAlgebra.Basis.SMul

/-! The three branch factors in the exact model and the regularized norm
of the value of an irreducible closed abscissa. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

open Polynomial Edge01Abel Edge01SelmerRank
open MagicSquareCenter.MixedKummerNorm (norm_aeval_resultant)
noncomputable section

abbrev R (c : ℚ) : ℚ[X] := X^2-C c
abbrev a : ℚ := 462^2*105
abbrev b : ℚ := 240^2*385
abbrev F := monicModel ℚ

theorem model_map (K : Type*) [Field K] [Algebra ℚ K] :
    (monicModel ℚ).map (algebraMap ℚ K)=monicModel K := by
  simp [monicModel,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]

private theorem model_parts : F=X*R a*R b := by norm_num [F,monicModel,R,a,b]

private def theta (n : ℕ) (l : ℚ) : QuadraticField n :=
  algebraMap ℚ (QuadraticField n) l*quadraticGenerator n

abbrev thetaA : QuadraticField 105 := theta 105 462
abbrev thetaB : QuadraticField 385 := theta 385 240

private def scaledBasis (n : ℕ) (l : ℚ) (ln : l≠0) : PowerBasis ℚ (QuadraticField n) :=
  let B := quadraticPowerBasis n
  { gen := theta n l
    dim := B.dim
    basis := B.basis.unitsSMul (fun i => (Units.mk0 l ln)^(i:ℕ))
    basis_eq_pow := by
      intro i
      rw [Module.Basis.unitsSMul_apply,B.basis_eq_pow]
      change (l^(i:ℕ):ℚ) • (quadraticGenerator n)^(i:ℕ)=_
      simp only [Algebra.smul_def,map_pow,theta,mul_pow] }

private theorem theta_sq (n : ℕ) (l : ℚ) :
    (theta n l)^2=algebraMap ℚ (QuadraticField n) (l^2*n) := by
  apply Subtype.ext
  change ((l:ℝ)*Real.sqrt n)^2=((l^2*(n:ℚ):ℚ):ℝ)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  push_cast
  rfl

private theorem minpoly_theta (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l : ℚ) (ln : l≠0) :
    minpoly ℚ (theta n l)=R (l^2*n) := by
  let B := scaledBasis n l ln
  have int : IsIntegral ℚ (theta n l) := B.isIntegral_gen
  have d : (minpoly ℚ (theta n l)).natDegree=2 := by
    change (minpoly ℚ B.gen).natDegree=2
    exact B.natDegree_minpoly.trans (quadraticPowerBasis_dim n nsq)
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int)
    (monic_X_pow_sub_C _ (by decide : 2≠0))
  · apply minpoly.dvd
    simp [theta_sq]
  · rw [natDegree_X_pow_sub_C,d]

private theorem nsqA : ¬IsSquare (105:ℚ) := by decide +kernel
private theorem nsqB : ¬IsSquare (385:ℚ) := by decide +kernel
private theorem minA : minpoly ℚ thetaA=R a := minpoly_theta 105 nsqA 462 (by norm_num)
private theorem minB : minpoly ℚ thetaB=R b := minpoly_theta 385 nsqB 240 (by norm_num)

private theorem norm_eval (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l : ℚ) (ln : l≠0) (p : ℚ[X]) :
    Algebra.norm ℚ ((p.map (algebraMap ℚ (QuadraticField n))).eval (theta n l))=
      (R (l^2*n)).resultant p := by
  let B := scaledBasis n l ln
  let _ : FiniteDimensional ℚ (QuadraticField n) := B.finite
  rw [eval_map,←aeval_def]
  change Algebra.norm ℚ (aeval B.gen p)=_
  rw [norm_aeval_resultant B]
  change (minpoly ℚ (theta n l)).resultant p=_
  rw [minpoly_theta n nsq l ln]

abbrev Kummer {K : Type*} [Field K] [Algebra ℚ K] (θ : K) (p : ℚ[X]) : K :=
  kummerBranchValue (monicModel K) θ (p.map (algebraMap ℚ K))

/-- The product on representatives, with the original signs in all three factors. -/
def normValue (p : ℚ[X]) : ℚ :=
  Kummer (0:ℚ) p * Algebra.norm ℚ (Kummer thetaA p) * Algebra.norm ℚ (Kummer thetaB p)

private theorem norm_cast (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (c : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (QuadraticField n) c)=c^2 := by
  let B := quadraticPowerBasis n
  let _ : FiniteDimensional ℚ (QuadraticField n) := B.finite
  rw [Algebra.norm_algebraMap,B.finrank,quadraticPowerBasis_dim n nsq]

private theorem value_off {K : Type*} [Field K] [Algebra ℚ K] (θ : K)
    {p : ℚ[X]} (M : p.Monic) (h : aeval θ p≠0) :
    Kummer θ p=(-1)^p.natDegree*aeval θ p := by
  rw [aeval_def,←eval_map] at h ⊢
  unfold Kummer
  rw [kummerBranchValue_of_eval_ne_zero _ _ (M.map _) h,
    natDegree_map_eq_of_injective (algebraMap ℚ K).injective]

/-- At the branch support the quotient by the derivative cancels the
first-order vanishing of the branch polynomial. -/
private theorem value_own {K : Type*} [Field K] {θ : K} {f p q : K[X]}
    (M : p.Monic) (F : f=p*q) (h : p.eval θ=0) (simple : f.derivative.eval θ≠0) :
    kummerBranchValue f θ p= -(q.eval θ)⁻¹ / (-1)^p.natDegree := by
  have D : f.derivative.eval θ=p.derivative.eval θ*q.eval θ := by
    simp [F,derivative_mul,h]
  have dn : p.derivative.eval θ≠0 := by
    intro E
    exact simple (by rw [D,E,zero_mul])
  have c₀ : (taylor θ p).coeff 0=0 := (taylor_coeff_zero θ p).trans h
  have c₁ : (taylor θ p).coeff 1≠0 := (taylor_coeff_one θ p).trans_ne dn
  have degree : (taylor θ p).natTrailingDegree=1 := by
    apply le_antisymm (natTrailingDegree_le_of_ne_zero c₁)
    exact Nat.one_le_iff_ne_zero.mpr (natTrailingDegree_eq_zero.not.mpr
      (not_or.mpr ⟨(taylor_eq_zero _ _).not.mpr M.ne_zero,not_not.mpr c₀⟩))
  have ratio : p.derivative.eval θ*(f.derivative.eval θ)⁻¹=(q.eval θ)⁻¹ := by
    rw [D,mul_inv,←mul_assoc,mul_inv_cancel₀ dn,one_mul]
  simp only [kummerBranchValue,branchValue,signedHead,degree,pow_one,trailingCoeff,
    taylor_coeff_one,M.leadingCoeff,mul_one,mul_neg,ratio]

private theorem simple {K : Type*} [Field K] [CharZero K] {θ : K}
    (root : (monicModel K).eval θ=0) : (monicModel K).derivative.eval θ≠0 := by
  intro E
  obtain ⟨p,q,H⟩ := monicModel_smooth K
  simpa only [eval_add,eval_mul,eval_one,root,E,mul_zero,add_zero,zero_ne_one]
    using congrArg (eval θ) H

private theorem off_quad (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l : ℚ) (ln : l≠0)
    {p : ℚ[X]} (M : p.Monic) (h : aeval (theta n l) p≠0) :
    Algebra.norm ℚ (Kummer (theta n l) p)=(R (l^2*n)).resultant p := by
  have s : Algebra.norm ℚ (-1:QuadraticField n)=1 := by
    simpa using norm_cast n nsq (-1)
  rw [value_off _ M h,map_mul,map_pow,s,one_pow,one_mul,aeval_def,←eval_map,
    norm_eval n nsq l ln]

private theorem off_rat {p : ℚ[X]} (M : p.Monic) (h : p.eval 0≠0) :
    Kummer (0:ℚ) p=(-1)^p.natDegree*p.eval 0 := by
  simpa using value_off (0:ℚ) M (by simpa using h)

private theorem resultant_X (p : ℚ[X]) : (X:ℚ[X]).resultant p=p.eval 0 := by
  have E : (X:ℚ[X])-C (0:ℚ)=X := by simp
  have H := resultant_X_sub_C_left p p.natDegree (0:ℚ) le_rfl
  rw [E] at H
  simpa only [natDegree_X] using H

private theorem resultant_mul (f g p : ℚ[X]) (fn : f≠0) (gn : g≠0) :
    (f*g).resultant p=f.resultant p*g.resultant p := by
  rw [natDegree_mul fn gn,resultant_mul_left _ _ _ _ le_rfl]

private theorem rmonic (x : ℚ) : (R x).Monic := monic_X_pow_sub_C _ (by decide)
private theorem rdegree (x : ℚ) : (R x).natDegree=2 := natDegree_X_pow_sub_C

private theorem norm_closed_point {p : ℚ[X]} [Fact (Irreducible p)] (M : p.Monic) (q : ℚ[X]) :
    Algebra.norm ℚ (aeval (AdjoinRoot.root p) q)=p.resultant q := by
  let B := AdjoinRoot.powerBasis M.ne_zero
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := B.finite
  have H := norm_aeval_resultant B q
  exact H.trans (congrArg (fun r : ℚ[X] => r.resultant q)
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic M))

/-- Nonbranch irreducible factors are norms of the square of the
ordinate in their own residue field. -/
theorem off_factor_square {p q : ℚ[X]} (I : Irreducible p) (M : p.Monic)
    (D : p ∣ F-q^2) (off : ¬p ∣ F) : IsSquare (normValue p) := by
  have h₀ : p.eval 0≠0 := by
    intro E
    have H : X ∣ p := by simpa using (dvd_iff_isRoot (a:=0)).mpr E
    have P := (irreducible_X.associated_of_dvd I H).symm
    exact off ((eq_of_monic_of_associated M monic_X P).symm ▸
      (show (X:ℚ[X]) ∣ F from ⟨R a*R b,by rw [model_parts]; ring⟩))
  have h (n : ℕ) (l : ℚ) (nsq : ¬IsSquare (n:ℚ)) (ln : l≠0)
      (div : R (l^2*n) ∣ F) : aeval (theta n l) p≠0 := by
    intro E
    have H := minpoly.dvd ℚ (theta n l) E
    rw [minpoly_theta n nsq l ln] at H
    have Ir : Irreducible (R (l^2*n)) := by
      rw [←minpoly_theta n nsq l ln]
      exact minpoly.irreducible (scaledBasis n l ln).isIntegral_gen
    exact off ((Ir.associated_of_dvd I H).symm.dvd.trans div)
  have hA := h 105 462 nsqA (by norm_num) (show R a ∣ F from ⟨X*R b,by rw [model_parts]; ring⟩)
  have hB := h 385 240 nsqB (by norm_num) (show R b ∣ F from ⟨X*R a,by rw [model_parts]; ring⟩)
  have N : normValue p=(-1:ℚ)^p.natDegree*F.resultant p := by
    unfold normValue
    have NA : Algebra.norm ℚ (Kummer thetaA p)=(R a).resultant p :=
      off_quad 105 nsqA 462 (by norm_num) M hA
    have NB : Algebra.norm ℚ (Kummer thetaB p)=(R b).resultant p :=
      off_quad 385 nsqB 240 (by norm_num) M hB
    rw [off_rat M h₀,NA,NB,model_parts]
    rw [resultant_mul _ _ _ (mul_ne_zero X_ne_zero (rmonic a).ne_zero) (rmonic b).ne_zero,
      resultant_mul _ _ _ X_ne_zero (rmonic a).ne_zero,resultant_X]
    ring
  let _ : Fact (Irreducible p) := ⟨I⟩
  let x := AdjoinRoot.root p
  have P : aeval x p=0 := (AdjoinRoot.aeval_eq (f:=p) p).trans AdjoinRoot.mk_self
  obtain ⟨r,H⟩ := D
  have E : aeval x F=(aeval x q)^2 := sub_eq_zero.mp (by
    simpa only [map_sub,map_pow,map_mul,P,zero_mul] using congrArg (aeval x) H)
  have FR : F.natDegree=5 := monicModel_degree ℚ
  have sign : (-1:ℚ)^(F.natDegree*p.natDegree)=(-1:ℚ)^p.natDegree := by
    rw [FR,pow_mul]
    norm_num
  refine (isSquare_iff_exists_sq _).mpr ⟨Algebra.norm ℚ (aeval x q),?_⟩
  rw [N,resultant_comm F p,sign,←mul_assoc,←mul_pow]
  norm_num
  rw [←norm_closed_point M F,E,map_pow]

private theorem eval_quad (n : ℕ) (l c : ℚ) :
    aeval (theta n l) (R c)=algebraMap ℚ (QuadraticField n) (l^2*n-c) := by
  simp [R,theta_sq,map_sub]

private theorem own_quad (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l : ℚ) (ln : l≠0)
    (c : ℚ) (fac : F=R (l^2*n)*(X*R c)) :
    Algebra.norm ℚ (Kummer (theta n l) (R (l^2*n)))=(-(l^2*n)*(l^2*n-c)^2)⁻¹ := by
  let K := QuadraticField n
  let i := algebraMap ℚ K
  let t := theta n l
  let _ : FiniteDimensional ℚ K := (quadraticPowerBasis n).finite
  have P : monicModel K=((R (l^2*n)).map i)*((X*R c).map i) := by
    rw [←model_map]
    change F.map i=_
    rw [fac,Polynomial.map_mul]
  have z : ((R (l^2*n)).map i).eval t=0 := by
    rw [eval_map,←aeval_def,eval_quad,sub_self,map_zero]
  have rt : (monicModel K).eval t=0 := by rw [P,eval_mul,z,zero_mul]
  have H := value_own ((rmonic (l^2*n)).map i) P z (simple rt)
  rw [natDegree_map_eq_of_injective i.injective,rdegree] at H
  have N : Algebra.norm ℚ t=-(l^2*n) := by
    have E := norm_eval n nsq l ln X
    rw [Polynomial.map_X,eval_X,resultant_comm,resultant_X,rdegree] at E
    simpa [R,t] using E
  have E : (((X*R c).map i).eval t)=t*i (l^2*n-c) := by
    rw [eval_map,←aeval_def,map_mul,aeval_X,eval_quad]
  change Algebra.norm ℚ (kummerBranchValue (monicModel K) t ((R (l^2*n)).map i))=_
  rw [H,E,show (-1:K)^2=1 by norm_num,div_one,neg_eq_neg_one_mul,map_mul,
    Algebra.norm_inv,map_mul,N,norm_cast n nsq]
  have s : Algebra.norm ℚ (-1:K)=1 := by simpa using norm_cast n nsq (-1)
  rw [s,one_mul]

private theorem off_quad_on_quad (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l c : ℚ)
    (sep : l^2*n≠c) :
    Algebra.norm ℚ (Kummer (theta n l) (R c))=(l^2*n-c)^2 := by
  have nz : aeval (theta n l) (R c)≠0 := by
    rw [eval_quad]
    exact (map_ne_zero (algebraMap ℚ (QuadraticField n))).mpr (sub_ne_zero.mpr sep)
  rw [value_off _ (rmonic c) nz,rdegree,show (-1:QuadraticField n)^2=1 by norm_num,
    one_mul,eval_quad,norm_cast n nsq]

private theorem norm_X_quad (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (l : ℚ) (ln : l≠0)
    (c : ℚ) (hc : c=l^2*n) :
    Algebra.norm ℚ (Kummer (theta n l) (X:ℚ[X]))=-c := by
  have nz : theta n l≠0 := by
    intro E
    have H := theta_sq n l
    rw [E,zero_pow (by decide : 2≠0)] at H
    have U : (0:ℚ)=l^2*n := (algebraMap ℚ (QuadraticField n)).injective
      ((map_zero (algebraMap ℚ (QuadraticField n))).trans H)
    have nn : (n:ℚ)≠0 := by
      intro N
      apply nsq
      rw [N]
      exact ⟨0,by simp⟩
    exact (mul_ne_zero (pow_ne_zero _ ln) nn) U.symm
  have E := off_quad n nsq l ln (p:=X) monic_X (by simpa using nz)
  rw [←hc,resultant_comm,resultant_X,rdegree] at E
  simpa [R] using E

theorem branch_roots :
    ((monicModel ℚ).map (algebraMap ℚ ℚ)).eval 0=0 ∧
    ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 105))).eval thetaA=0 ∧
    ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 385))).eval thetaB=0 := by
  have E (n : ℕ) (l : ℚ) : aeval (theta n l) (R (l^2*n))=0 := by
    rw [eval_quad,sub_self,map_zero]
  have EA : aeval thetaA (R a)=0 := E 105 462
  have EB : aeval thetaB (R b)=0 := E 385 240
  refine ⟨?_,?_,?_⟩
  · rw [model_map]
    change F.eval 0=0
    rw [model_parts]
    simp
  · change (F.map _).eval thetaA=0
    rw [eval_map,←aeval_def,model_parts,map_mul,map_mul,EA,mul_zero,zero_mul]
  · change (F.map _).eval thetaB=0
    rw [eval_map,←aeval_def,model_parts,map_mul,EB,mul_zero]

/-- Each of the three exact branch factors has total regularized norm one. -/
theorem branch_factors_norm :
    normValue (X:ℚ[X])=1 ∧ normValue (R a)=1 ∧ normValue (R b)=1 := by
  have fa : F=R a*(X*R b) := by rw [model_parts]; ring
  have fb : F=R b*(X*R a) := by rw [model_parts]; ring
  have N0 : Kummer (0:ℚ) X=(a*b)⁻¹ := by
    have Eq : F=X*(R a*R b) := by rw [model_parts,mul_assoc]
    have z : F.eval 0=0 := by rw [Eq]; simp
    have H := value_own monic_X Eq (by simp : (X:ℚ[X]).eval 0=0) (simple z)
    change kummerBranchValue (monicModel ℚ) 0 ((X:ℚ[X]).map (algebraMap ℚ ℚ))=_
    rw [Polynomial.map_X,H,natDegree_X]
    simp [R]
  have nA : Algebra.norm ℚ (Kummer thetaA X)=-a :=
    norm_X_quad 105 nsqA 462 (by norm_num) a rfl
  have nB : Algebra.norm ℚ (Kummer thetaB X)=-b :=
    norm_X_quad 385 nsqB 240 (by norm_num) b rfl
  have na : Algebra.norm ℚ (Kummer thetaA (R a))=(-a*(a-b)^2)⁻¹ :=
    own_quad 105 nsqA 462 (by norm_num) b fa
  have nb : Algebra.norm ℚ (Kummer thetaB (R b))=(-b*(b-a)^2)⁻¹ :=
    own_quad 385 nsqB 240 (by norm_num) a fb
  have xa : Algebra.norm ℚ (Kummer thetaA (R b))=(a-b)^2 :=
    off_quad_on_quad 105 nsqA 462 b (by norm_num [a,b])
  have xb : Algebra.norm ℚ (Kummer thetaB (R a))=(b-a)^2 :=
    off_quad_on_quad 385 nsqB 240 a (by norm_num [a,b])
  have off₀ (c : ℚ) (cn : c≠0) : Kummer (0:ℚ) (R c)=-c := by
    rw [off_rat (rmonic c) (by simpa [R] using cn),rdegree]
    simp [R]
  refine ⟨?_,?_,?_⟩
  · rw [normValue,N0,nA,nB]
    norm_num [a,b]
  · rw [normValue,off₀ a (by norm_num [a]),na,xb]
    norm_num [a,b]
  · rw [normValue,off₀ b (by norm_num [b]),xa,nb]
    norm_num [a,b]

/-- Every monic irreducible chart factor has square total norm,
including all closed branch points. -/
theorem factor_norm_square {p q : ℚ[X]} (I : Irreducible p) (M : p.Monic)
    (D : p ∣ F-q^2) : IsSquare (normValue p) := by
  by_cases off : p ∣ F
  · rw [model_parts] at off
    rcases I.prime.dvd_mul.mp off with h|h
    · rcases I.prime.dvd_mul.mp h with h|h
      · rw [eq_of_monic_of_associated M monic_X (I.associated_of_dvd irreducible_X h),
          branch_factors_norm.1]
        exact ⟨1,by simp⟩
      · have Ir : Irreducible (R a) := minA ▸
          minpoly.irreducible (scaledBasis 105 462 (by norm_num)).isIntegral_gen
        rw [eq_of_monic_of_associated M (rmonic a) (I.associated_of_dvd Ir h),
          branch_factors_norm.2.1]
        exact ⟨1,by simp⟩
    · have Ir : Irreducible (R b) := minB ▸
        minpoly.irreducible (scaledBasis 385 240 (by norm_num)).isIntegral_gen
      rw [eq_of_monic_of_associated M (rmonic b) (I.associated_of_dvd Ir h),
        branch_factors_norm.2.2]
      exact ⟨1,by simp⟩
  · exact off_factor_square I M D off

#print axioms branch_factors_norm
#print axioms factor_norm_square

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

