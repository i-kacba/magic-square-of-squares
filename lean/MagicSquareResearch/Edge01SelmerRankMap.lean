import MagicSquareResearch.Edge01SelmerRankChart
import MagicSquareResearch.Edge01SelmerRankHermite
import MagicSquareResearch.MixedDyadicDivisorsRows
import Mathlib.Analysis.Real.Sqrt

/-! The three branch evaluations as homomorphisms on the exact affine class group. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass class_remove_square)
noncomputable section

private abbrev model (K : Type*) [Field K] [Algebra ℚ K] : K[X] :=
  (monicModel ℚ).map (algebraMap ℚ K)

private theorem model_map (K : Type*) [Field K] [Algebra ℚ K] :
    model K=monicModel K := by
  simp [model,monicModel,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]

section Branch

variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem root_simple {θ : K} (h : (model K).eval θ=0) :
    (model K).derivative.eval θ≠0 := by
  intro E
  have cop := (monicModel_smooth ℚ).map (Polynomial.mapRingHom (algebraMap ℚ K))
  change IsCoprime (model K) ((monicModel ℚ).derivative.map (algebraMap ℚ K)) at cop
  rw [←derivative_map] at cop
  obtain ⟨a,b,G⟩ := cop
  have H := congrArg (eval θ) G
  simp only [eval_add,eval_mul,eval_one] at H
  change a.eval θ*(model K).eval θ+b.eval θ*(model K).derivative.eval θ=1 at H
  rw [h,E,mul_zero,mul_zero,add_zero] at H
  exact zero_ne_one H

private theorem chartKummerValue_ne {θ : K} (h : (model K).eval θ=0) (A : Chart) :
    chartKummerValue θ A≠0 := by
  let p := (scaledPolynomial A.u).map (algebraMap ℚ K)
  have pn : p≠0 := by
    intro E
    apply A.monic.ne_zero
    apply scaledPolynomial.injective
    rw [map_zero]
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp E
  change kummerBranchValue (model K) θ p≠0
  unfold kummerBranchValue branchValue signedHead
  exact div_ne_zero (mul_ne_zero
    (trailingCoeff_nonzero_iff_nonzero.mpr ((taylor_eq_zero _ _).not.mpr pn))
    (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (root_simple h)))))
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (leadingCoeff_ne_zero.mpr pn))

omit [Algebra ℚ K] in
private theorem squareClass_mul {a b : K} (an : a≠0) (bn : b≠0) :
    squareClass (a*b) (mul_ne_zero an bn)=squareClass a an*squareClass b bn := by
  unfold squareClass
  rw [show Units.mk0 (a*b) (mul_ne_zero an bn)=Units.mk0 a an*Units.mk0 b bn from Units.ext rfl,
    map_mul]

omit [Algebra ℚ K] in
private theorem squareClass_one : squareClass (1:K) one_ne_zero=1 := by
  unfold squareClass
  rw [show Units.mk0 (1:K) one_ne_zero=(1:Kˣ) from Units.ext rfl,map_one]

omit [Algebra ℚ K] in
private theorem squareClass_of_square {a : K} (an : a≠0) (hs : IsSquare a) :
    squareClass a an=1 := by
  obtain ⟨s,e⟩ := hs.exists_sq
  have sn : s≠0 := by intro z; exact an (by simp [e,z])
  exact (class_remove_square one_ne_zero sn an (by simpa using e)).trans squareClass_one

omit [Algebra ℚ K] in
private theorem squareClass_order {a : K} (an : a≠0) :
    squareClass a an*squareClass a an=1 := by
  rw [←squareClass_mul an an]
  exact squareClass_of_square _ ⟨a,rfl⟩

private def chartSquareClass {θ : K} (root : (model K).eval θ=0) (A : Chart) : SquareClasses K :=
  squareClass (chartKummerValue θ A) (chartKummerValue_ne root A)

private theorem chartSquareClass_list {θ : K} (root : (model K).eval θ=0) (L : List Chart)
    (rel : (L.map chartClass).sum=0) : (L.map (chartSquareClass root)).prod=1 := by
  have H := chart_kummer_principal_relation θ root L rel
  let value := chartKummerValue θ
  have nonzero (M : List Chart) : (M.map value).prod≠0 := by
    apply List.prod_ne_zero
    intro mem
    obtain ⟨A,_,e⟩ := List.mem_map.mp mem
    exact chartKummerValue_ne root A e
  have factored (M : List Chart) :
      squareClass (M.map value).prod (nonzero M)=(M.map (chartSquareClass root)).prod := by
    induction M with
    | nil => exact squareClass_one
    | cons A M ih =>
      change squareClass (value A*(M.map value).prod) _ =
        chartSquareClass root A*(M.map (chartSquareClass root)).prod
      rw [squareClass_mul (chartKummerValue_ne root A) (nonzero M),ih]
      rfl
  rw [←factored]
  exact squareClass_of_square _ H

private theorem same_squareClass {θ : K} (root : (model K).eval θ=0)
    {A B : Chart} (h : chartClass A=chartClass B) :
    chartSquareClass root A=chartSquareClass root B := by
  have R : ([A,conjugate B].map chartClass).sum=0 := by
    simpa [h] using class_conjugate B
  have E := chartSquareClass_list root _ R
  change chartSquareClass root A*(chartSquareClass root B*1)=1 at E
  rw [mul_one (chartSquareClass root B)] at E
  calc
    _ = chartSquareClass root A*(chartSquareClass root B*chartSquareClass root B) := by
      have S : chartSquareClass root B*chartSquareClass root B=1 :=
        squareClass_order (chartKummerValue_ne root B)
      rw [S,mul_one (chartSquareClass root A)]
    _ = _ := by rw [←mul_assoc (chartSquareClass root A) (chartSquareClass root B),E,one_mul (chartSquareClass root B)]

private noncomputable def chartRep (G : DivisorClass) : Chart := (exists_chart G).choose

private theorem chartRep_spec (G : DivisorClass) : chartClass (chartRep G)=G :=
  (exists_chart G).choose_spec

/-- The actual square-class evaluation at a branch abscissa in any
rational coefficient field containing that abscissa. -/
def branchKummer (θ : K) (root : (model K).eval θ=0) :
    DivisorClass →+ Additive (SquareClasses K) := by
  let f (G : DivisorClass) := chartSquareClass root (chartRep G)
  have H (a b : DivisorClass) : f (a+b)=f a*f b := by
    let A := chartRep a
    let B := chartRep b
    let C := chartRep (a+b)
    have R : ([A,B,conjugate C].map chartClass).sum=0 := by
      have ha : chartClass A=a := chartRep_spec a
      have hb : chartClass B=b := chartRep_spec b
      have hc : chartClass C=a+b := chartRep_spec _
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←add_assoc,
        ha,hb,←hc] using class_conjugate C
    have E := chartSquareClass_list root _ R
    change f a*(f b*(f (a+b)*1))=1 at E
    rw [mul_one (f (a+b)),←mul_assoc (f a) (f b)] at E
    have S : f (a+b)*f (a+b)=1 := squareClass_order (chartKummerValue_ne root C)
    calc
      _ = (f a*f b*f (a+b))*f (a+b) := by rw [E,one_mul (f (a+b))]
      _ = _ := by rw [mul_assoc (f a*f b),S,mul_one (f a*f b)]
  refine {toFun := fun G => Additive.ofMul (f G),map_zero' := ?_,map_add' := fun a b => H a b}
  have E := H 0 0
  rw [add_zero] at E
  change f 0=1
  exact E.trans (squareClass_order (chartKummerValue_ne root (chartRep 0)))

theorem branchKummer_on_chart (θ : K) (root : (model K).eval θ=0) (A : Chart) :
    branchKummer θ root (chartClass A)=
      Additive.ofMul (squareClass (chartKummerValue θ A) (chartKummerValue_ne root A)) :=
  congrArg Additive.ofMul (same_squareClass root (chartRep_spec (chartClass A)))

theorem branchKummer_double (θ : K) (root : (model K).eval θ=0) (a : DivisorClass) :
    branchKummer θ root (2 • a)=0 := by
  rw [map_nsmul,two_nsmul]
  change chartSquareClass root (chartRep a)*chartSquareClass root (chartRep a)=1
  exact squareClass_order (chartKummerValue_ne root (chartRep a))

end Branch

/-- The actual quadratic coefficient field, with the positive real choice of root. -/
abbrev QuadraticField (n : ℕ) := ↥(IntermediateField.adjoin ℚ ({Real.sqrt (n:ℝ)} : Set ℝ))

private def sqrtGenerator (n : ℕ) : QuadraticField n :=
  ⟨Real.sqrt (n:ℝ),IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

private theorem sqrtGenerator_sq (n : ℕ) : sqrtGenerator n^2=(n:QuadraticField n) := by
  apply Subtype.ext
  exact Real.sq_sqrt (Nat.cast_nonneg n)

private theorem zero_root : (model ℚ).eval 0=0 := by
  rw [model_map]
  simp [monicModel]

private theorem first_root : (model (QuadraticField 105)).eval (462*sqrtGenerator 105)=0 := by
  rw [model_map]
  simp [monicModel,eval_mul,eval_sub,eval_pow,mul_pow,sqrtGenerator_sq]

private theorem second_root : (model (QuadraticField 385)).eval (240*sqrtGenerator 385)=0 := by
  rw [model_map]
  simp [monicModel,eval_mul,eval_sub,eval_pow,mul_pow,sqrtGenerator_sq]

abbrev EtaleSquareClasses :=
  Additive (SquareClasses ℚ) ×
    Additive (SquareClasses (QuadraticField 105)) ×
      Additive (SquareClasses (QuadraticField 385))

/-- The odd-degree descent values in the three factors of the exact étale algebra. -/
def etaleEvaluation : DivisorClass →+ EtaleSquareClasses :=
  (branchKummer 0 zero_root).prod
    ((branchKummer _ first_root).prod (branchKummer _ second_root))

theorem etaleEvaluation_double (a : DivisorClass) : etaleEvaluation (2 • a)=0 := by
  apply Prod.ext
  · exact branchKummer_double _ _ a
  · apply Prod.ext <;> exact branchKummer_double _ _ a

#print axioms branchKummer
#print axioms etaleEvaluation_double
#print axioms branchKummer_on_chart
#print axioms etaleEvaluation

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
