import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Exact recovery from both signed grid equations. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual

def sumError (v : Fin 4 → G) : G := v 2-(v 0+v 1)
def diffError (v : Fin 4 → G) : G := v 3-(v 0-v 1)

private theorem norm_nonzero_pos {z : G} (h : z≠0) : 0<normZ z := by
  change 0<z.re^2+z.im^2
  by_cases r : z.re=0
  · have i : z.im≠0 := by
      intro i
      apply h
      ext <;> assumption
    rw [r,zero_pow (by decide : 2≠0),zero_add]
    exact sq_pos_of_ne_zero i
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero r) (sq_nonneg _)

private theorem triangle_three (x y z : G) :
    normZ (x+y+z)≤3*(normZ x+normZ y+normZ z) := by
  change ((x+y+z).re)^2+((x+y+z).im)^2≤
    3*((x.re^2+x.im^2)+(y.re^2+y.im^2)+(z.re^2+z.im^2))
  simp only [Zsqrtd.re_add,Zsqrtd.im_add]
  nlinarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.re-z.re),sq_nonneg (y.re-z.re),
    sq_nonneg (x.im-y.im),sq_nonneg (x.im-z.im),sq_nonneg (y.im-z.im)]

private theorem norm_neg (z : G) : normZ (-z)=normZ z := by
  change (-z).re^2+(-z).im^2=z.re^2+z.im^2
  simp only [Zsqrtd.re_neg,Zsqrtd.im_neg,neg_sq]

private theorem parallel (x y : G) : normZ (x+y)+normZ (x-y)=2*(normZ x+normZ y) := by
  change (x+y).re^2+(x+y).im^2+((x-y).re^2+(x-y).im^2)=
    2*((x.re^2+x.im^2)+(y.re^2+y.im^2))
  simp only [Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
  ring

private theorem real_eq {x : G} (h : x.im=0) : star x=x := by
  ext <;> simp [Zsqrtd.re_star,Zsqrtd.im_star,h]

private theorem error_bound (v : Fin 4 → G) {N : ℤ} (norm : ∀ j, normZ (v j)=N) :
    normZ (sumError v)≤9*N ∧ normZ (diffError v)≤9*N := by
  have E : sumError v=v 2+-v 0+-v 1 := by unfold sumError; ring
  have F : diffError v=v 3+-v 0+v 1 := by unfold diffError; ring
  constructor
  · rw [E]
    simpa [norm_neg,norm,show ∀ x : ℤ, 3*(x+x+x)=9*x by intro x; ring] using
      triangle_three (v 2) (-v 0) (-v 1)
  · rw [F]
    simpa [norm_neg,norm,show ∀ x : ℤ, 3*(x+x+x)=9*x by intro x; ring] using
      triangle_three (v 3) (-v 0) (v 1)

/-- Two signed projections with a common fourth-power factor determine
one exact phase. Their errors are collinear, a nonzero error recovers the
conjugate quotient, and its norm bounds the block independently of the
other details of the grid. -/
theorem exact_recovery {B : G} {v : Fin 4 → G} {N : ℤ}
    (Bn : B≠0) (cop : IsCoprime (star B) B) (Npos : 0<N)
    (norm : ∀ j, normZ (v j)=N)
    (left : (B^4*sumError v).im=0) (right : (B^4*diffError v).im=0) :
    sumError v*star (diffError v)=star (sumError v)*diffError v ∧
    ∃ q : G, (q=sumError v ∨ q=diffError v) ∧ q≠0 ∧
      (star B)^4∣q ∧ B^4*q=(star B)^4*star q ∧ (normZ B)^4≤9*N := by
  let L := sumError v
  let R := diffError v
  have eq {q : G} (h : (B^4*q).im=0) : B^4*q=(star B)^4*star q := by
    simpa only [star_mul,star_pow,mul_comm] using (real_eq h).symm
  have cross : L*star R=star L*R := by
    apply mul_left_cancel₀ (pow_ne_zero 4 Bn)
    calc
      B^4*(L*star R) = (B^4*L)*star R := by ring
      _ = ((star B)^4*star L)*star R := by rw [eq left]
      _ = ((star B)^4*star R)*star L := by ring
      _ = (B^4*R)*star L := by rw [←eq right]
      _ = B^4*(star L*R) := by ring
  have one : L≠0 ∨ R≠0 := by
    by_contra! h
    have H₁ : v 2=v 0+v 1 := sub_eq_zero.mp h.1
    have H₂ : v 3=v 0-v 1 := sub_eq_zero.mp h.2
    have X := parallel (v 0) (v 1)
    rw [←H₁,←H₂] at X
    simp only [norm] at X
    omega
  have bounds := error_bound v norm
  have Q : ∃ q : G, (q=L ∨ q=R) ∧ q≠0 ∧ (B^4*q).im=0 ∧ normZ q≤9*N := by
    rcases one with l|r
    · exact ⟨L,Or.inl rfl,l,left,bounds.1⟩
    · exact ⟨R,Or.inr rfl,r,right,bounds.2⟩
  obtain ⟨q,pos,qn,real,cap⟩ := Q
  have D : (star B)^4∣q := by
    apply (cop.pow_left.pow_right).dvd_of_dvd_mul_left
    rw [eq real]
    exact dvd_mul_right ..
  have H : (normZ B)^4∣normZ q := by
    obtain ⟨r,E⟩ := D
    rw [E,normZ_mul,normZ_pow,normZ_star]
    exact dvd_mul_right ..
  exact ⟨cross,q,pos,qn,D,eq real,(Int.le_of_dvd (norm_nonzero_pos qn) H).trans cap⟩

/-- The factor left after dividing by the conjugate fourth power is an
ordinary integer. This recovers the primitive fourth power from the
nonzero error up to a rational sign. -/
theorem integer_factor_of_recovery {B q : G} (Bn : B≠0)
    (divides : (star B)^4∣q) (phase : B^4*q=(star B)^4*star q) :
    ∃ t : ℤ, q=(t:G)*(star B)^4 := by
  obtain ⟨x,E⟩ := divides
  have C : (B^4*(star B)^4)*x=(B^4*(star B)^4)*star x := by
    rw [E,star_mul,star_pow,star_star] at phase
    linear_combination phase
  have sn : star B≠0 := by
    intro q
    apply Bn
    simpa using congrArg star q
  have F : x=star x := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 Bn) (pow_ne_zero 4 sn)) C
  have coord := congrArg (fun z : G => z.im) F
  have Xi : x.im=0 := by
    rw [Zsqrtd.im_star] at coord
    omega
  have X : x=(x.re:G) := by
    ext <;> simp [Xi,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  refine ⟨x.re,?_⟩
  calc
    q = (star B)^4*x := E
    _ = (star B)^4*(x.re:G) := congrArg (fun z : G => (star B)^4*z) X
    _ = (x.re:G)*(star B)^4 := mul_comm _ _

#print axioms exact_recovery
#print axioms integer_factor_of_recovery
end MagicSquareCenter.OneInteriorFourThree

