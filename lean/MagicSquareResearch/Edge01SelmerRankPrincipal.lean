import MagicSquareResearch.Edge01SelmerRankModel
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse

/-! Regularized evaluation of the principal norm at any root of the monic model. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- At a simple branch point, remove the vanishing power of the local
abscissa and use -1/F'(θ) for each removed factor. -/
def branchValue (f : K[X]) (θ : K) (p : K[X]) : K :=
  let q := taylor θ p
  q.trailingCoeff * (- (f.derivative.eval θ)⁻¹)^q.natTrailingDegree

private theorem taylor_subtraction (p q : K[X]) (h : p≠0)
    (lt : p.natTrailingDegree<q.natTrailingDegree) :
    (p-q).natTrailingDegree=p.natTrailingDegree ∧ (p-q).trailingCoeff=p.trailingCoeff := by
  have E : (p-q).coeff p.natTrailingDegree=p.trailingCoeff := by
    rw [coeff_sub,coeff_eq_zero_of_lt_natTrailingDegree lt,sub_zero,trailingCoeff]
  have en : (p-q).coeff p.natTrailingDegree≠0 :=
    E.trans_ne (trailingCoeff_nonzero_iff_nonzero.mpr h)
  have D : (p-q).natTrailingDegree=p.natTrailingDegree := by
    refine (natTrailingDegree_le_of_ne_zero en).antisymm (le_natTrailingDegree ?_ ?_)
    · exact fun eq => en (by simp [eq])
    · intro m hm
      rw [coeff_sub,coeff_eq_zero_of_lt_natTrailingDegree hm,
        coeff_eq_zero_of_lt_natTrailingDegree (hm.trans lt),sub_zero]
  exact ⟨D,by rw [trailingCoeff,D,E]⟩

private theorem local_branch_norm (f : K[X]) (θ : K) (root : f.eval θ=0)
    (simple : f.derivative.eval θ≠0) (r s : K[X]) (nz : r≠0 ∨ s≠0) :
    IsSquare (branchValue f θ (r^2-f*s^2)) := by
  let F := taylor θ f
  let R := taylor θ r
  let S := taylor θ s
  let a := f.derivative.eval θ
  let c := -a⁻¹
  have f₀ : F.coeff 0=0 := (taylor_coeff_zero θ f).trans root
  have f₁ : F.coeff 1=a := taylor_coeff_one θ f
  have fn : F≠0 := by
    intro E
    apply simple
    change a=0
    rw [←f₁,E,coeff_zero]
  have fd : F.natTrailingDegree=1 := by
    refine (natTrailingDegree_le_of_ne_zero (f₁.trans_ne simple)).antisymm
      (le_natTrailingDegree fn ?_)
    intro m hm
    have e : m=0 := by omega
    rwa [e]
  have fc : F.trailingCoeff=a := by rw [trailingCoeff,fd,f₁]
  have cancel : (-a)*c=1 := by
    dsimp [c]
    rw [neg_mul_neg,mul_inv_cancel₀ simple]
  change IsSquare ((taylor θ (r^2-f*s^2)).trailingCoeff *
    c^(taylor θ (r^2-f*s^2)).natTrailingDegree)
  have E : taylor θ (r^2-f*s^2)=R^2-F*S^2 := by
    rw [map_sub,taylor_pow,taylor_mul,taylor_pow]
  rw [E]
  have evenTerm (hn : R≠0) :
      (R^2).natTrailingDegree=2*R.natTrailingDegree ∧
        (R^2).trailingCoeff=R.trailingCoeff^2 := by
    rw [pow_two,natTrailingDegree_mul hn hn,trailingCoeff_mul]
    exact ⟨by omega,by rw [pow_two]⟩
  have oddTerm (hn : S≠0) :
      (F*S^2).natTrailingDegree=1+2*S.natTrailingDegree ∧
        (F*S^2).trailingCoeff=a*S.trailingCoeff^2 := by
    rw [pow_two,natTrailingDegree_mul fn (mul_ne_zero hn hn),natTrailingDegree_mul hn hn,
      fd,trailingCoeff_mul,trailingCoeff_mul,fc]
    exact ⟨by omega,by rw [pow_two]⟩
  have evenSquare :
      IsSquare (R.trailingCoeff^2*c^(2*R.natTrailingDegree)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨R.trailingCoeff*c^R.natTrailingDegree,?_⟩
    rw [mul_pow,←pow_mul,mul_comm R.natTrailingDegree]
  have oddSquare :
      IsSquare (-(a*S.trailingCoeff^2)*c^(1+2*S.natTrailingDegree)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨S.trailingCoeff*c^S.natTrailingDegree,?_⟩
    rw [pow_add,pow_one,mul_pow,←pow_mul,mul_comm S.natTrailingDegree]
    calc
      -(a*S.trailingCoeff^2)*(c*c^(2*S.natTrailingDegree)) =
          ((-a)*c)*(S.trailingCoeff^2*c^(2*S.natTrailingDegree)) := by ring
      _ = _ := by rw [cancel,one_mul]
  have negative (p : K[X]) : (-p).trailingCoeff=-p.trailingCoeff := by
    rw [trailingCoeff,natTrailingDegree_neg,coeff_neg,trailingCoeff]
  by_cases rn : R=0
  · have sn : S≠0 := (taylor_eq_zero _ _).not.mpr (nz.resolve_left (not_not_intro ((taylor_eq_zero _ _).mp rn)))
    rw [rn,zero_pow (by decide : 2≠0),zero_sub,natTrailingDegree_neg,negative,
      (oddTerm sn).1,(oddTerm sn).2]
    exact oddSquare
  by_cases sn : S=0
  · rw [sn,zero_pow (by decide : 2≠0),mul_zero,sub_zero,(evenTerm rn).1,(evenTerm rn).2]
    exact evenSquare
  have rd := (evenTerm rn).1
  have sd := (oddTerm sn).1
  rcases lt_or_gt_of_ne (show (R^2).natTrailingDegree≠(F*S^2).natTrailingDegree by omega) with L|L
  · obtain ⟨D,C⟩ := taylor_subtraction _ _ (pow_ne_zero _ rn) L
    rw [D,C,rd,(evenTerm rn).2]
    exact evenSquare
  · obtain ⟨D,C⟩ := taylor_subtraction _ _ (mul_ne_zero fn (pow_ne_zero _ sn)) L
    rw [←neg_sub,natTrailingDegree_neg,negative,D,C,sd,(oddTerm sn).2]
    exact oddSquare

set_option maxHeartbeats 650000 in
/-- This includes principal generators that vanish at the branch point. -/
theorem monic_principal_branch_square [Algebra ℚ K] (θ : K)
    (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0)
    (simple : ((monicModel ℚ).map (algebraMap ℚ K)).derivative.eval θ≠0)
    (z : MonicAffine) (nz : z≠0) :
    IsSquare (branchValue ((monicModel ℚ).map (algebraMap ℚ K)) θ
      ((QuadraticAlgebra.norm z).map (algebraMap ℚ K))) := by
  have form : QuadraticAlgebra.norm z=z.re^2-(monicModel ℚ)*z.im^2 := by
    simp [QuadraticAlgebra.norm_def,pow_two,mul_assoc]
  rw [form,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
  apply local_branch_norm _ _ root simple
  by_contra! h
  apply nz
  apply QuadraticAlgebra.ext
  · exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp h.1
  · exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp h.2

/-- The factor imposed by the unique point at infinity. -/
def signedHead (p : K[X]) : K := (-1)^p.natDegree*p.leadingCoeff

/-- The signed monic value of p at the branch abscissa. -/
def kummerBranchValue (f : K[X]) (θ : K) (p : K[X]) : K :=
  branchValue f θ p / signedHead p

theorem kummerBranchValue_mul (f : K[X]) (θ : K) {p q : K[X]}
    (pn : p≠0) (qn : q≠0) :
    kummerBranchValue f θ (p*q)=kummerBranchValue f θ p*kummerBranchValue f θ q := by
  unfold kummerBranchValue branchValue signedHead
  dsimp only
  rw [taylor_mul,trailingCoeff_mul,
    natTrailingDegree_mul ((taylor_eq_zero _ _).not.mpr pn) ((taylor_eq_zero _ _).not.mpr qn),
    natDegree_mul pn qn,leadingCoeff_mul,pow_add,pow_add,←mul_div_mul_comm]
  congr 1 <;> ring

/-- Away from the branch support this is the usual signed evaluation. -/
theorem kummerBranchValue_of_eval_ne_zero (f : K[X]) (θ : K) {p : K[X]}
    (M : p.Monic) (en : p.eval θ≠0) :
    kummerBranchValue f θ p=(-1)^p.natDegree*p.eval θ := by
  have E : (taylor θ p).coeff 0≠0 := (taylor_coeff_zero θ p).trans_ne en
  have td : (taylor θ p).natTrailingDegree=0 :=
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero E)
  unfold kummerBranchValue branchValue signedHead
  dsimp only
  rw [td,pow_zero,mul_one,trailingCoeff_eq_coeff_zero E,taylor_coeff_zero,M.leadingCoeff,mul_one,
    div_eq_mul_inv,←inv_pow,inv_neg,inv_one,mul_comm]

private theorem signedHead_norm_square (z : MonicAffine) :
    IsSquare (signedHead (QuadraticAlgebra.norm z)) := by
  let f := monicModel ℚ
  let p := z.re^2
  let q := f*z.im^2
  have E : QuadraticAlgebra.norm z=p-q := by
    simp [p,q,f,QuadraticAlgebra.norm_def,pow_two,mul_assoc]
  have dp : p.natDegree=2*z.re.natDegree := natDegree_pow _ _
  have pc : p.leadingCoeff=z.re.leadingCoeff^2 := leadingCoeff_pow _ _
  have even (d : ℕ) : (-1:ℚ)^(2*d)=1 := by rw [pow_mul]; norm_num
  have odd (d : ℕ) : (-1:ℚ)^(5+2*d)= -1 := by rw [pow_add,even]; norm_num
  rw [E]
  by_cases sn : z.im=0
  · have qz : q=0 := by simp [q,sn]
    rw [qz,sub_zero,signedHead,dp,pc,even,one_mul]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
  have fn : f≠0 := (monicModel_monic ℚ).ne_zero
  have dq : q.natDegree=5+2*z.im.natDegree := by
    dsimp [q]
    rw [natDegree_mul fn (pow_ne_zero _ sn),monicModel_degree,natDegree_pow]
  have qc : q.leadingCoeff=z.im.leadingCoeff^2 := by
    change (f*z.im^2).leadingCoeff=z.im.leadingCoeff^2
    rw [leadingCoeff_mul,leadingCoeff_pow,(monicModel_monic ℚ).leadingCoeff,one_mul]
  rcases lt_or_gt_of_ne (show p.natDegree≠q.natDegree by omega) with L|L
  · rw [signedHead,natDegree_sub_eq_right_of_natDegree_lt L,
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree L),dq,qc,odd]
    refine (isSquare_iff_exists_sq _).mpr ⟨z.im.leadingCoeff,?_⟩
    ring
  · rw [signedHead,natDegree_sub_eq_left_of_natDegree_lt L,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree L),dp,pc,even,one_mul]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

private theorem signedHead_map [Algebra ℚ K] (p : ℚ[X]) :
    signedHead (p.map (algebraMap ℚ K))=algebraMap ℚ K (signedHead p) := by
  unfold signedHead
  rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
    leadingCoeff_map_of_injective (algebraMap ℚ K).injective,map_mul,map_pow,map_neg,map_one]

/-- Every nonzero principal norm is killed by the normalized square class
at every branch abscissa, including the ramified factors of its support. -/
theorem monic_principal_kummer_square [Algebra ℚ K] (θ : K)
    (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0)
    (z : MonicAffine) (nz : z≠0) :
    IsSquare (kummerBranchValue ((monicModel ℚ).map (algebraMap ℚ K)) θ
      ((QuadraticAlgebra.norm z).map (algebraMap ℚ K))) := by
  let f := (monicModel ℚ).map (algebraMap ℚ K)
  have simple : f.derivative.eval θ≠0 := by
    intro E
    have H := (monicModel_smooth ℚ).map (Polynomial.mapRingHom (algebraMap ℚ K))
    change IsCoprime f ((monicModel ℚ).derivative.map (algebraMap ℚ K)) at H
    rw [←derivative_map] at H
    obtain ⟨a,b,G⟩ := H
    have W := congrArg (eval θ) G
    simp only [eval_add,eval_mul,eval_one] at W
    change eval θ a * eval θ f + eval θ b * eval θ f.derivative = 1 at W
    have rr : f.eval θ=0 := root
    rw [rr,E,mul_zero,mul_zero,add_zero] at W
    exact zero_ne_one W
  unfold kummerBranchValue
  rw [signedHead_map]
  exact (monic_principal_branch_square θ root simple z nz).div
    ((signedHead_norm_square z).map (algebraMap ℚ K))

#print axioms kummerBranchValue_mul
#print axioms kummerBranchValue_of_eval_ne_zero
#print axioms monic_principal_kummer_square

#print axioms monic_principal_branch_square

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
