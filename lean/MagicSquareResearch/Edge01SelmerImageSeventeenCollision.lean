import MagicSquareResearch.Edge01SelmerImageGood

/-! The two groups of branch roots, viewed in any common valued extension
at 17. This isolates the collision in a form suitable for norming closed points. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

open Polynomial Edge01Abel Edge01SelmerImage
open Edge01SelmerRank (kummerBranchValue kummerBranchValue_of_eval_ne_zero branchValue signedHead)
open scoped Classical
noncomputable section

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- The signed linear evaluation, including the branch point. -/
private def linearValue (θ x : F) : F :=
  if θ=x then ((monicModel F).derivative.eval θ)⁻¹ else x-θ

private theorem kummer_linear (θ x : F) :
    kummerBranchValue (monicModel F) θ (X-C x)=linearValue θ x := by
  by_cases h : θ=x
  · subst x
    have T : taylor θ (X-C θ)=X := by simp
    simp [linearValue,kummerBranchValue,branchValue,signedHead,T,trailingCoeff]
  · rw [linearValue,if_neg h,kummerBranchValue_of_eval_ne_zero _ _ (monic_X_sub_C x)]
    · simp [eval_sub]
    · simpa [eval_sub] using sub_ne_zero.mpr h

/-- Product of the signed regularized evaluations at the two roots
of the factor with constant term `-c`. -/
def pairedValue (c d x : F) : F :=
  if x^2=c then (x*(x^2-d))⁻¹ else x^2-c

private theorem pair_at_root [CharZero F] {c d t : F} (ts : t^2=c) (tn : t≠0) (cd : c≠d)
    (der : (monicModel F).derivative.eval t=(2*t)*(t*(t^2-d))) :
    linearValue t t*linearValue (-t) t=(t*(t^2-d))⁻¹ := by
  have neg : -t≠t := by
    intro E
    apply tn
    linear_combination -(1/2:F)*E
  rw [linearValue,if_pos rfl,linearValue,if_neg neg,sub_neg_eq_add,←two_mul,der]
  have C : t^2-d≠0 := sub_ne_zero.mpr (ts.trans_ne cd)
  field_simp [tn,C]

private theorem pair_exact [CharZero F] {c d θ x : F} (sq : θ^2=c) (cn : c≠0) (cd : c≠d)
    (der : ∀ t : F, t^2=c → (monicModel F).derivative.eval t=(2*t)*(t*(t^2-d))) :
    linearValue θ x*linearValue (-θ) x=pairedValue c d x := by
  have tn : θ≠0 := by
    intro E
    apply cn
    simpa [E] using sq.symm
  by_cases X : x^2=c
  · have eq : (x-θ)*(x+θ)=0 := by linear_combination X-sq
    rcases mul_eq_zero.mp eq with h|h
    · have h' := sub_eq_zero.mp h
      subst x
      rw [pairedValue,if_pos sq]
      exact pair_at_root sq tn cd (der _ sq)
    · have h' : x= -θ := eq_neg_of_add_eq_zero_left h
      have N : (-θ)^2=c := by simpa using sq
      subst x
      rw [pairedValue,if_pos N,mul_comm]
      simpa only [neg_neg] using pair_at_root N (neg_ne_zero.mpr tn) cd (der _ N)
  · have hp : θ≠x := fun h => X (h ▸ sq)
    have hm : -θ≠x := fun h => X (by rw [←h,neg_sq,sq])
    rw [pairedValue,if_neg X,linearValue,if_neg hp,linearValue,if_neg hm]
    linear_combination -sq

private theorem derivative_a (t : F) (ht : t^2=a) :
    (monicModel F).derivative.eval t=(2*t)*(t*(t^2-b)) := by
  rw [eval_derivative]
  unfold Edge01SelmerImage.slope
  rw [show t^4=(t^2)^2 by ring,show (2*t)*(t*(t^2-b))=2*(t^2)*(t^2-b) by ring,ht]
  ring

private theorem derivative_b (t : F) (ht : t^2=b) :
    (monicModel F).derivative.eval t=(2*t)*(t*(t^2-a)) := by
  rw [eval_derivative]
  unfold Edge01SelmerImage.slope
  rw [show t^4=(t^2)^2 by ring,show (2*t)*(t*(t^2-a))=2*(t^2)*(t^2-a) by ring,ht]
  ring

theorem paired_values_exact [CharZero F] {θ τ x : F} (sa : θ^2=a) (sb : τ^2=b) :
    kummerBranchValue (monicModel F) θ (X-C x)*
      kummerBranchValue (monicModel F) (-θ) (X-C x)=pairedValue a b x ∧
    kummerBranchValue (monicModel F) τ (X-C x)*
      kummerBranchValue (monicModel F) (-τ) (X-C x)=pairedValue b a x := by
  simp only [kummer_linear]
  exact ⟨pair_exact sa (by norm_num [a]) (by norm_num [a,b]) derivative_a,
    pair_exact sb (by norm_num [b]) (by norm_num [a,b]) derivative_b⟩

private theorem unit_abscissa (V : Valuation F Γ) {c x : F}
    (unit : V c=1) (close : V (x^2-c)<1) : V x=1 := by
  have sq : (V x)^2=1 := by
    rw [←map_pow,show x^2=c+(x^2-c) by ring,
      V.map_add_eq_of_lt_left (close.trans_eq unit.symm),unit]
  rcases lt_trichotomy (V x) 1 with h|h|h
  · exact (ne_of_lt (pow_lt_one₀ zero_le h (by decide : 2≠0)) sq).elim
  · exact h
  · exact (ne_of_gt (one_lt_pow₀ h (by decide : 2≠0)) sq).elim

/-- The factor data at a place above 17. The collision distance is the
valuation of 17 itself, also over ramified extensions. -/
theorem seventeen_factor_data (V : Valuation F Γ)
    (p2 : V (2:F)=1) (p3 : V (3:F)=1) (p5 : V (5:F)=1)
    (p7 : V (7:F)=1) (p11 : V (11:F)=1) :
    V (a:F)=1 ∧ V (b:F)=1 ∧ V ((a:F)-b)=V (17:F) := by
  have A : (a:F)=2^2*3^3*5*7^3*11^2 := by norm_num [a]
  have B : (b:F)=2^8*3^2*5^3*7*11 := by norm_num [b]
  have D : (a:F)-b=2^2*3^2*5*7*11*17 := by norm_num [a,b]
  refine ⟨?_,?_,?_⟩
  · simp only [A,map_mul,map_pow,p2,p3,p5,p7,p11,one_pow,mul_one]
  · simp only [B,map_mul,map_pow,p2,p3,p5,p7,p11,one_pow,mul_one]
  · rw [D]
    simp only [map_mul,map_pow,p2,p3,p5,p7,p11,one_pow,mul_one,one_mul]

/-- Unequal valuations of the two unregularized factors occur only in
the shared branch residue class. The larger multiplicative value is
the value of the exact separation `a-b`. -/
theorem collision_support (V : Valuation F Γ) (unit : V (a:F)=1)
    (close : V ((a:F)-b)<1) {x : F}
    (different : V (x^2-a)≠V (x^2-b)) :
    V x=1 ∧ max (V (x^2-a)) (V (x^2-b))=V ((a:F)-b) := by
  let A := x^2-a
  let B := x^2-b
  have E : B-A=(a:F)-b := by dsimp [A,B]; ring
  have H : A-B= -((a:F)-b) := by dsimp [A,B]; ring
  rcases lt_or_gt_of_ne different with L|L
  · have J := congrArg V E
    rw [V.map_sub_eq_of_lt_left L] at J
    exact ⟨unit_abscissa V unit (L.trans (J.trans_lt close)),(max_eq_right L.le).trans J⟩
  · have J := congrArg V H
    rw [V.map_sub_eq_of_lt_left L,Valuation.map_neg] at J
    exact ⟨unit_abscissa V unit (J.trans_lt close),(max_eq_left L.le).trans J⟩

/-- The ratio of the two paired signed valuations is a square at every
closed point after passing to a common valued extension. This statement
includes infinity disks, collision disks and the regularized branch points. -/
theorem paired_valuation_ratio [CharZero F] (V : Valuation F Γ) (ua : V (a:F)=1) (ub : V (b:F)=1)
    (close : V ((a:F)-b)<1) {x y : F} (eqn : y^2=f x) :
    IsSquare (V (pairedValue a b x)/V (pairedValue b a x)) := by
  have ab : (a:F)≠b := by norm_num [a,b]
  by_cases A : x^2=(a:F)
  · have B : x^2≠(b:F) := A.trans_ne ab
    have X : V x=1 := unit_abscissa V ua (by rw [A,sub_self,map_zero]; exact zero_lt_one)
    rw [pairedValue,if_pos A,pairedValue,if_neg B,Valuation.map_inv,map_mul,X,one_mul,A]
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨(V ((a:F)-b))⁻¹,by rw [div_eq_mul_inv,pow_two]⟩
  by_cases B : x^2=(b:F)
  · have X : V x=1 := unit_abscissa V ub (by rw [B,sub_self,map_zero]; exact zero_lt_one)
    rw [pairedValue,if_neg A,pairedValue,if_pos B,Valuation.map_inv,map_mul,X,one_mul,B]
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨V ((b:F)-a),by rw [div_eq_mul_inv,inv_inv,pow_two]⟩
  rw [pairedValue,if_neg A,pairedValue,if_neg B]
  have vn : V (x^2-b)≠0 := (V.ne_zero_iff).mpr (sub_ne_zero.mpr B)
  by_cases same : V (x^2-a)=V (x^2-b)
  · rw [same,div_self vn]
    exact ⟨1,by simp⟩
  have X := (collision_support V ua close same).1
  have H := congrArg V eqn
  rw [f,map_pow,map_mul,map_mul,X,one_mul] at H
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨V y/V (x^2-b),?_⟩
  rw [div_pow,H,pow_two (V (x^2-b)),mul_div_mul_right _ _ vn]

#print axioms paired_values_exact
#print axioms seventeen_factor_data
#print axioms collision_support
#print axioms paired_valuation_ratio
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

