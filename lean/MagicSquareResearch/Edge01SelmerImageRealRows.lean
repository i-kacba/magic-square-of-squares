import MagicSquareResearch.Edge01SelmerImageReal
import MagicSquareResearch.EdgeOtherJacobiansFullTwo

/-! The sign conditions in the exact packed order and the actual real
row reducer of FullTwo. The private constants are referenced by their
kernel names to keep this comparison outside the existing certificate. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

open Edge01Abel Edge01SelmerRank
open Edge01SelmerImageNorm (pairValue)
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
noncomputable section

open Lean Elab Term in
elab "fullTwoDecl%" field:ident : term => do
  let name := mkPrivateNameCore `MagicSquareResearch.EdgeOtherJacobiansFullTwo
    (`MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians.FullTwo ++ field.getId)
  unless (← getEnv).contains name do
    throwError "FullTwo declaration is unavailable: {name}"
  return mkConst name

private abbrev fullSign := fullTwoDecl% sign
private abbrev fullCode := fullTwoDecl% code
private abbrev fullBasis := fullTwoDecl% localBasis
private abbrev fullReduce := fullTwoDecl% reduce

private def bit (x : ℝ) : ℕ := if x<0 then 1 else 0

private theorem real_sign (r c d : ℝ) (rp : 0<r) (nz : c+d*r≠0) :
    (if c*d≥0 then (if c<0 ∨ d<0 then 1 else 0)
      else if c^2<r^2*d^2 then (if d<0 then 1 else 0)
      else if c<0 then 1 else 0) = bit (c+d*r) := by
  by_cases cd : 0≤c*d
  · rw [if_pos cd]
    rcases mul_nonneg_iff.mp cd with ⟨cp,dp⟩|⟨cm,dm⟩
    · have h := add_nonneg cp (mul_nonneg dp rp.le)
      simp [bit,cp.not_gt,dp.not_gt,h.not_gt]
    · have h : c+d*r<0 := lt_of_le_of_ne (add_nonpos cm (mul_nonpos_of_nonpos_of_nonneg dm rp.le)) nz
      have neg : c<0 ∨ d<0 := by
        by_contra! H
        have C := le_antisymm cm H.1
        have D := le_antisymm dm H.2
        simp [C,D] at nz
      simp [bit,h,neg]
  · rw [if_neg cd]
    rcases mul_neg_iff.mp (lt_of_not_ge cd) with ⟨cp,dm⟩|⟨cm,dp⟩
    · have P := mul_neg_of_neg_of_pos dm rp
      have E : c^2<r^2*d^2 ↔ c+d*r<0 := by
        rw [show r^2*d^2=(-(d*r))^2 by ring,sq_lt_sq₀ cp.le (neg_nonneg.mpr P.le)]
        constructor <;> intro H <;> linarith only [H]
      simp [bit,E,dm,cp.not_gt]
    · have P := mul_pos dp rp
      have E : c^2<r^2*d^2 ↔ 0<c+d*r := by
        rw [←neg_sq c,show r^2*d^2=(d*r)^2 by ring,sq_lt_sq₀ (neg_nonneg.mpr cm.le) P.le]
        constructor <;> intro H <;> linarith only [H]
      by_cases h : 0<c+d*r
      · simp [bit,E.mpr h,dp.not_gt,h.not_gt]
      · have neg : c+d*r<0 := lt_of_le_of_ne (le_of_not_gt h) nz
        have test : ¬ c^2<r^2*d^2 := fun T => h (E.mp T)
        simp only [bit,if_neg test,if_pos neg,if_pos cm]

private theorem full_sign_eq (n : ℕ) (np : 0<n) (c d : ℚ)
    (nz : (c:ℝ)+(d:ℝ)*Real.sqrt n≠0) :
    fullSign n c d=bit ((c:ℝ)+(d:ℝ)*Real.sqrt n) := by
  have n0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have sr := Real.sq_sqrt n0
  have rp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast np)
  have cd : (0≤c*d) ↔ (0≤(c:ℝ)*(d:ℝ)) := by norm_cast
  have C : c<0 ↔ (c:ℝ)<0 := by norm_cast
  have D : d<0 ↔ (d:ℝ)<0 := by norm_cast
  have Q : c^2<(n:ℚ)*d^2 ↔ (c:ℝ)^2<(Real.sqrt n)^2*(d:ℝ)^2 := by rw [sr]; norm_cast
  change (if c*d≥0 then (if c<0 ∨ d<0 then 1 else 0)
    else if c^2<(n:ℚ)*d^2 then (if d<0 then 1 else 0) else if c<0 then 1 else 0)=_
  simp only [cd,C,D,Q]
  exact real_sign _ _ _ rp nz

private theorem positive_pair (n : ℕ) (c d : ℚ) :
    positiveEmbedding n (pairValue n (c,d))=(c:ℝ)+(d:ℝ)*Real.sqrt n := by
  simp [pairValue,map_add,map_mul,positive_generator]

private theorem negative_pair (n : ℕ) (H : ¬IsSquare (n:ℚ)) (c d : ℚ) :
    negativeEmbedding n H (pairValue n (c,d))=(c:ℝ)+((-d:ℚ):ℝ)*Real.sqrt n := by
  simp [pairValue,map_add,map_mul,negative_generator,mul_neg,neg_mul]

/-- FullTwo packs the rational sign, the two 105 signs and the two 385
signs in that order. In each quadratic field it puts the positive root
first, so the permutation from curve order is 2, 4, 0, 3, 1. -/
private def packed (v : Fin 5 → ℝ) : ℕ :=
  bit (v 2)+2*((bit (v 4)+2*bit (v 0))+4*(bit (v 3)+2*bit (v 1)))

private theorem rational_bit (q : ℚ) :
    (if q<0 then (1:ℕ) else 0)=bit (algebraMap ℚ ℝ q) := by
  have E : q<0 ↔ (q:ℝ)<0 := by norm_cast
  unfold bit
  change (if q<0 then (1:ℕ) else 0)=(if (q:ℝ)<0 then 1 else 0)
  by_cases h : q<0
  · rw [if_pos h,if_pos (E.mp h)]
  · rw [if_neg h,if_neg (fun t => h (E.mpr t))]

private theorem packed_eq (q : ℚ) (u w : ℚ × ℚ)
    (H : Allowed (coordinates q (pairValue 105 u) (pairValue 385 w))) :
    fullCode 0 (q,u,w)=packed (coordinates q (pairValue 105 u) (pairValue 385 w)) := by
  rcases u with ⟨c,d⟩
  rcases w with ⟨e,f⟩
  have aPlus := full_sign_eq 105 (by decide) c d (by
    rw [←positive_pair]
    exact H.nonzero 4)
  have aMinus := full_sign_eq 105 (by decide) c (-d) (by
    rw [←negative_pair 105 nsqA]
    exact H.nonzero 0)
  have bPlus := full_sign_eq 385 (by decide) e f (by
    rw [←positive_pair]
    exact H.nonzero 3)
  have bMinus := full_sign_eq 385 (by decide) e (-f) (by
    rw [←negative_pair 385 nsqB]
    exact H.nonzero 1)
  change (if q<0 then 1 else 0)+2*((fullSign 105 c d+2*fullSign 105 c (-d))+
    4*(fullSign 385 e f+2*fullSign 385 e (-f)))=_
  rw [rational_bit,aPlus,aMinus,bPlus,bMinus,←positive_pair,←negative_pair 105 nsqA,
    ←positive_pair,←negative_pair 385 nsqB]
  rfl

private theorem equal_bits {x y : ℝ} (xn : x≠0) (yn : y≠0) (h : 0<x ↔ 0<y) :
    bit x=bit y := by
  by_cases p : 0<x
  · simp [bit,p.not_gt,(h.mp p).not_gt]
  · have X : x<0 := lt_of_le_of_ne (le_of_not_gt p) xn
    have Y : y<0 := lt_of_le_of_ne (le_of_not_gt (fun z => p (h.mpr z))) yn
    simp [bit,X,Y]

private theorem packed_allowed {v : Fin 5 → ℝ} (H : Allowed v) :
    packed v=0 ∨ packed v=10 ∨ packed v=17 ∨ packed v=27 := by
  have Z : bit (v 0)=0 := by simp [bit,H.least.not_gt]
  unfold packed
  rw [Z,equal_bits (H.nonzero 1) (H.nonzero 2) H.lower,
    equal_bits (H.nonzero 3) (H.nonzero 4) H.upper]
  by_cases h : v 2<0 <;> by_cases k : v 4<0 <;> norm_num [bit,h,k]

/-- The basis really used at infinity in the finite FullTwo matrix. -/
theorem fullTwo_real_basis : fullBasis 0=[27,10] := by decide +kernel

/-- The real sign code of the actual class is killed by the real
reducer of FullTwo. The pair representatives may be arbitrary. -/
theorem fullTwo_real_reduce (G : DivisorClass) (q : ℚ) (u w : ℚ × ℚ)
    (qn : q≠0) (un : pairValue 105 u≠0) (wn : pairValue 385 w≠0)
    (hq : Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1)
    (hu : Additive.ofMul (squareClass (pairValue 105 u) un)=(etaleEvaluation G).2.1)
    (hw : Additive.ofMul (squareClass (pairValue 385 w) wn)=(etaleEvaluation G).2.2) :
    fullReduce (fullBasis 0) (fullCode 0 (q,u,w))=0 := by
  have H := etaleEvaluation_real G qn un wn hq hu hw
  rw [packed_eq q u w H,fullTwo_real_basis]
  rcases packed_allowed H with h|h|h|h <;> rw [h] <;> decide +kernel

private theorem pair_exists (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) (x : QuadraticField n) :
    ∃ c : ℚ × ℚ, pairValue n c=x := by
  let B := quadraticPowerBasis n
  let T := B.basis.reindex (finCongr (quadraticPowerBasis_dim n nsq))
  have V (i : Fin 2) : T i=(quadraticGenerator n)^(i:ℕ) := by
    rw [Module.Basis.reindex_apply,B.basis_eq_pow]
    rfl
  refine ⟨(T.repr x 0,T.repr x 1),?_⟩
  have H := T.sum_repr x
  rw [Fin.sum_univ_two] at H
  simpa only [pairValue,V,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Algebra.smul_def,mul_one] using H

private theorem representative {K : Type*} [Field K] (x : Additive (SquareClasses K)) :
    ∃ (a : K) (hn : a≠0), Additive.ofMul (squareClass a hn)=x := by
  obtain ⟨u,h⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α:=Kˣ) 2).range (Additive.toMul x)
  refine ⟨(u:K),u.ne_zero,?_⟩
  have E : Units.mk0 (u:K) u.ne_zero=u := Units.ext rfl
  have D : squareClass (u:K) u.ne_zero=Additive.toMul x := by
    simpa only [squareClass,E] using h
  exact congrArg Additive.ofMul D

/-- Every exact class has rational-pair coordinates with vanishing
FullTwo real reduction. -/
theorem fullTwo_real_exists (G : DivisorClass) :
    ∃ (q : ℚ) (u w : ℚ × ℚ) (qn : q≠0) (un : pairValue 105 u≠0) (wn : pairValue 385 w≠0),
      Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1 ∧
      Additive.ofMul (squareClass (pairValue 105 u) un)=(etaleEvaluation G).2.1 ∧
      Additive.ofMul (squareClass (pairValue 385 w) wn)=(etaleEvaluation G).2.2 ∧
      fullReduce (fullBasis 0) (fullCode 0 (q,u,w))=0 := by
  obtain ⟨q,qn,hq⟩ := representative (etaleEvaluation G).1
  obtain ⟨U,un,hu⟩ := representative (etaleEvaluation G).2.1
  obtain ⟨W,wn,hw⟩ := representative (etaleEvaluation G).2.2
  obtain ⟨u,rfl⟩ := pair_exists 105 nsqA U
  obtain ⟨w,rfl⟩ := pair_exists 385 nsqB W
  exact ⟨q,u,w,qn,un,wn,hq,hu,hw,fullTwo_real_reduce G q u w qn un wn hq hu hw⟩

#print axioms fullTwo_real_exists
#print axioms fullTwo_real_basis
#print axioms fullTwo_real_reduce
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

