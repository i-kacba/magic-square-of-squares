import MagicSquareResearch.TripleLightAllHalfEdgeCurve

/-! The selected norm, primitive eighth-power lift, and actual board entries. -/
namespace MagicSquareCenter.TripleLightAllHalfEdge

open ThreePrimeResidual
open MagicSquareCenter.TripleLightSixAllHalf (lightWord heavyWord edgeKernel otherEdge)
open ThreePrimeResidual.SharedEdge.Balanced (Sign)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

def selectedNorm (P Q : G) (s t u : ℤ) : ℚ :=
  ((cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u^2:ℤ):ℚ) /
    ((cornerScale P Q*realMoment P Q s t u:ℤ):ℚ)

private theorem scale_ne_zero {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q)) :
    cornerScale P Q≠0 := by
  have H (z : ℤ) (h : Odd z) : z≠0 := by
    intro hz
    obtain ⟨k,K⟩ := h
    omega
  exact pow_ne_zero _ (mul_ne_zero (H _ po) (H _ qo))

/-- The selected norm has only one possible sign. The curve guarantees
its square is the kernel norm, and exact Gaussian lifting is separate. -/
theorem selectedNorm_square {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {s t u : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) (C : curve P Q s t u) :
    selectedNorm P Q s t u ^ 2 = (discriminant P Q s t u:ℚ) := by
  have nz : ((cornerScale P Q*realMoment P Q s t u:ℤ):ℚ)≠0 := by
    exact_mod_cast mul_ne_zero (scale_ne_zero po qo) (real_moment_ne_zero po qo S T U)
  rw [selectedNorm,div_pow]
  apply (div_eq_iff (pow_ne_zero _ nz)).mpr
  unfold curve at C
  have E := congrArg (fun z : ℤ => (z:ℚ)) C
  push_cast at E ⊢
  linear_combination E

theorem selectedNorm_iff {P Q : G} (po : Odd (normZ P)) (qo : Odd (normZ Q))
    {s t u m : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) :
    selectedNorm P Q s t u = (m:ℚ) ↔
      cornerScale P Q*realMoment P Q s t u*m =
        cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u^2 := by
  have nz : ((cornerScale P Q*realMoment P Q s t u:ℤ):ℚ)≠0 := by
    exact_mod_cast mul_ne_zero (scale_ne_zero po qo) (real_moment_ne_zero po qo S T U)
  rw [selectedNorm,div_eq_iff nz]
  constructor
  · intro E
    have H : ((cornerScale P Q ^ 2*discriminant P Q s t u-2*imagMoment P Q s t u^2:ℤ):ℚ) =
        ((cornerScale P Q*realMoment P Q s t u*m:ℤ):ℚ) := by
      rw [E]
      push_cast
      ring
    exact_mod_cast H.symm
  · intro E
    rw [←E]
    push_cast
    ring

/-- The primitive Gaussian direction is recovered by dividing by the
integer coordinate gcd, with the sign fixed by the selected norm. -/
theorem primitive_eighth_content {R B : G} (RP : EFEComposite.Primitive R)
    (ro : Odd (normZ R)) {k : ℤ} (H : B=(k:G)*star (R^8)) :
    Int.gcd B.re B.im = k.natAbs := by
  have cop := EFEComposite.primitive_pow RP ro 8
  rw [H]
  simp only [Int.gcd,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    Zsqrtd.re_star,Zsqrtd.im_star,mul_zero,zero_mul,add_zero,
    Int.natAbs_mul,Int.natAbs_neg,Nat.gcd_mul_left,cop,mul_one]

theorem selected_recovery_iff {P Q R : G}
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    (RP : EFEComposite.Primitive R) (Rgt : 1<normZ R)
    {s t u v : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) (V : Sign v) :
    SignedFit P Q R s t u v ↔
      ∃ k : ℤ, k≠0 ∧ edgeKernel P Q s t u=(k:G)*star (R^8) ∧
        selectedNorm P Q s t u=((k*(normZ R)^4:ℤ):ℚ) ∧
        0≤k*imagMoment P Q s t u*(v*offset (heavyWord P Q R)) := by
  rw [signed_recovery_iff po qo ro RP Rgt S T U V]
  simp only [selectedNorm_iff po qo S T U]

private theorem offset_pair {e : ℕ} (od : Odd ((e:ℤ)^2)) {W : G}
    (nw : normZ W=(e:ℤ)^2) (nz : offset W≠0) : Offset e |offset W| := by
  have nr : W.re^2+W.im^2=(e:ℤ)^2 := nw
  have plus : (e:ℤ)^2+offset W=(W.re+W.im)^2 := by
    simp only [offset,pow_two,Zsqrtd.im_mul]
    linear_combination -nr
  have minus : (e:ℤ)^2-offset W=(W.re-W.im)^2 := by
    simp only [offset,pow_two,Zsqrtd.im_mul]
    linear_combination -nr
  have pos (x : ℤ) (h : x≠0) : PositiveSquare (x^2) := by
    refine ⟨sq_pos_of_ne_zero h,x.natAbs,?_⟩
    rw [Int.natCast_natAbs,sq_abs]
  have np : W.re+W.im≠0 := by
    intro h
    have E : W.re= -W.im := by omega
    rw [E,neg_sq] at nr
    obtain ⟨k,K⟩ := od
    omega
  have nm : W.re-W.im≠0 := by
    intro h
    have E : W.re=W.im := by omega
    rw [E] at nr
    obtain ⟨k,K⟩ := od
    omega
  have plusSq := plus ▸ pos _ np
  have minusSq := minus ▸ pos _ nm
  refine ⟨abs_pos.mpr nz,?_⟩
  rcases le_total 0 (offset W) with h|h
  · simpa only [abs_of_nonneg h] using And.intro minusSq plusSq
  · simpa only [abs_of_nonpos h,sub_eq_add_neg,neg_neg] using And.intro plusSq minusSq

def words (P Q R : G) : Fin 4 → G :=
  ![lightWord P Q R,lightWord Q P R,lightWord R P Q,heavyWord P Q R]

/-- A recovered signed fit is a full square if the four actual absolute
offsets are positive and pairwise distinct. -/
theorem official_of_signed_fit {P Q R : G} {e : ℕ}
    (ec : (e:ℤ)=(normZ P*normZ Q*normZ R)^2)
    (po : Odd (normZ P)) (qo : Odd (normZ Q)) (ro : Odd (normZ R))
    {s t u v : ℤ} (S : Sign s) (T : Sign t) (U : Sign u) (V : Sign v)
    (board : SignedFit P Q R s t u v)
    (nz : ∀ j, offset (words P Q R j)≠0)
    (inj : Function.Injective (fun j => |offset (words P Q R j)|)) :
    type_of% @MagicSquares.exists_magic_square_squares := by
  have ho : Odd ((e:ℤ)^2) := by rw [ec]; exact ((po.mul qo).mul ro).pow.pow
  have he : 0<e := by
    by_contra! h
    have eq : e=0 := by omega
    simp [eq] at ho
  have edge : 2≤(3:Fin 4).val := by decide
  obtain ⟨a,b,F0,F1,F2,F3⟩ := (board_fit_iff (heavy:=3) edge).mpr ⟨s,t,u,v,S,T,U,V,board⟩
  have fit (j : Fin 4) : |offset (words P Q R j)|=|directions a b j| := by
    fin_cases j
    · exact F0
    · exact F1
    · exact F2
    · exact F3
  have nn (j : Fin 4) : normZ (words P Q R j)=(e:ℤ)^2 := by
    rw [ec]
    fin_cases j <;> simp [words,lightWord,heavyWord,normZ_pow,normZ_mul,normZ_star] <;> ring
  refine official_iff_offsets.mpr ⟨e,a,b,he,?_,?_⟩
  · intro i j h
    exact inj ((fit i).trans (h.trans (fit j).symm))
  · intro j
    rw [←fit j]
    exact offset_pair ho (nn j) (nz j)

#print axioms selectedNorm_square
#print axioms selected_recovery_iff
#print axioms primitive_eighth_content
#print axioms official_of_signed_fit
end MagicSquareCenter.TripleLightAllHalfEdge

