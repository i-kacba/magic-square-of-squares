import MagicSquareResearch.CornerFiber

namespace MagicSquareCornerFiber

open MagicSquareCorner MagicSquareCommonAbscissa

def shift (k : ℚ) := 4*k*(k-1)*(1-k)
def residue (k : ℚ) := 8*k*(k-1)*(1+k)
def sextic (k p : ℚ) :=
  (p^2-(2*k*(k-1))^2)*(p^2-(2*(k-1))^2)*(p^2-(4*k)^2)

theorem second_projection {u v k p : ℚ} (hu : u ≠ 0)
    (ec : cubic u k=u*p^2) (eq : quartic u k=u*(p*v)^2) :
    let T := p^2-shift k
    u*T=residue k ∧ (p*v*T)^2=sextic k p := by
  dsimp only
  have t : u*(p^2-shift k)=residue k := by
    unfold shift residue
    unfold cubic at ec
    linear_combination -ec
  have de : den u k*(p^2-shift k) =
      2*(1+k^2)*(p^2-shift k)+(1-k^2)*residue k := by
    unfold den
    linear_combination (1-k^2)*t
  have h : (p*v)^2=p^2-(den u k)^2 := by
    apply mul_left_cancel₀ hu
    unfold quartic at eq
    rw [ec] at eq
    linear_combination -eq
  refine ⟨t,?_⟩
  rw [mul_pow,h,sub_mul,← mul_pow (den u k),de]
  unfold shift residue sextic
  ring

/-- Only one negative real interval gives the three positive pair roots. -/
theorem canonical_interval {u v k p l : ℚ} (hu : 0 < u) (hu' : u < 1)
    (hv : v ≠ 0) (hk : k < 0) (hp : 0 < p) (hl : 0 < l)
    (e : p*l=lower u k) (q : quartic u k=u*(p*v)^2) :
    -1 < k ∧ k < -(1/3 : ℚ) ∧ (2-u)*(1-k)^2 > 4 := by
  have b : 0 < 2-u := by linarith
  have n : 0 < 1-k := by linarith
  have low : (2-u)*(1-k)^2 > 4 := by
    have pos := mul_pos hp hl
    rw [e] at pos
    unfold lower den at pos
    linarith only [pos]
  have z : 2 < (2-u)*(1-k) := by
    by_contra! h
    have bound := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2+(2-u)*(1-k) by positivity)
    have strict := mul_lt_mul_of_pos_left low b
    nlinarith only [bound,strict,hu']
  have m : (2-u)*k+u < 0 := by linarith only [z]
  have d : 0 < -(u*k-(2+u)) := by nlinarith only [mul_neg_of_pos_of_neg hu hk,hu]
  have f : 0 < -((2-u)*k-(2+u)) := by nlinarith only [mul_neg_of_pos_of_neg b hk,hu]
  have qq : 0 < quartic u k := by rw [q]; exact mul_pos hu (sq_pos_of_ne_zero (mul_ne_zero hp.ne' hv))
  rw [(fiber_identities u k).2.2] at qq
  have sign : 0 < (k+1)*((-(u*k-(2+u)))*(-((2-u)*k+u))*(-((2-u)*k-(2+u)))) := by
    linear_combination qq
  have kp := pos_of_mul_pos_left sign (le_of_lt (mul_pos (mul_pos d (neg_pos.mpr m)) f))
  refine ⟨by linarith only [kp],?_,low⟩
  by_contra! nk
  have small : (1-k)^2 ≤ (4/3 : ℚ)^2 := by
    exact pow_le_pow_left₀ n.le (show 1-k ≤ (4/3 : ℚ) by linarith) 2
  have upperBound := mul_le_mul_of_nonneg_left small b.le
  nlinarith only [upperBound,low,hu]

private theorem pair_recovery {a v z : ℚ} (hp : 0 < a+v) (hm : 0 < a-v)
    (h : z^2=a^2-v^2) :
    IsSquare (a+v) ∧ IsSquare (a-v) ↔ IsSquare (2*(a+|z|)) := by
  have hw : |z|^2=(a+v)*(a-v) := by rw [sq_abs,h]; ring
  constructor
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
    have sq : (|z|-b*c)*(|z|+b*c)=0 := by
      rw [hb,hc] at hw
      linear_combination hw
    rcases mul_eq_zero.mp sq with e | e
    · exact ⟨b+c,by linear_combination hb+hc+2*e⟩
    · exact ⟨b-c,by linear_combination hb+hc+2*e⟩
  · rintro ⟨t,et⟩
    have ht : t ≠ 0 := by intro e; rw [e,mul_zero] at et; linarith [abs_nonneg z]
    refine ⟨⟨(a+v+|z|)/t,?_⟩,⟨(a-v+|z|)/t,?_⟩⟩
    · field_simp [ht]; linear_combination -(a+v)*et-hw
    · field_simp [ht]; linear_combination -(a-v)*et-hw

def PairSquares (a v : ℚ) : Prop := IsSquare (a+v) ∧ IsSquare (a-v)

theorem reconstruct_six {u v k p : ℚ} (hu : 0 < u) (hv : 0 < v) (hsize : u+v < 1)
    (hp : p ≠ 0) (ec : cubic u k=u*p^2) (eq : quartic u k=u*(p*v)^2) :
    (PairSquares (1-u) v ∧ PairSquares 1 v ∧ PairSquares (1+u) v) ↔
      (IsSquare (2*((1-u)+|lower u k/p|)) ∧ IsSquare (2*(1+|den u k/p|)) ∧
       IsSquare (2*((1+u)+|upper u k/p|))) := by
  obtain ⟨el,em,er⟩ := decode hu.ne' hp ec eq
  have el' := pair_recovery (show 0 < (1-u)+v by linarith) (show 0 < (1-u)-v by linarith) el
  have em' := pair_recovery (show 0 < 1+v by linarith) (show 0 < 1-v by linarith)
    (show (den u k/p)^2=(1:ℚ)^2-v^2 by simpa using em)
  have er' := pair_recovery (show 0 < (1+u)+v by linarith) (show 0 < (1+u)-v by linarith) er
  unfold PairSquares
  rw [el',em',er']

theorem box_secant {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (hsize : u+v < 1)
    (b : Box u v) : ∃ k p : ℚ, -1 < k ∧ k < -(1/3 : ℚ) ∧ 0 < p ∧
    cubic u k=u*p^2 ∧ quartic u k=u*(p*v)^2 ∧
    u*(p^2-shift k)=residue k ∧ (p*v*(p^2-shift k))^2=sextic k p := by
  obtain ⟨l,m,r,hl,hm,hr,el,em,er⟩ := box_product_roots b
  have paired : Paired u v |l| |m| |r| := ⟨by simpa using el,by simpa using em,by simpa using er⟩
  obtain ⟨k,p,hk,hp,ec,eq,ep,_,_⟩ := encode hu (by linarith)
    (abs_pos.mpr hl) (abs_pos.mpr hm) (abs_pos.mpr hr) paired
  obtain ⟨lo,hi,_⟩ := canonical_interval hu (by linarith) hv.ne' hk hp (abs_pos.mpr hl) ep eq
  exact ⟨k,p,lo,hi,hp,ec,eq,second_projection hu.ne' ec eq⟩

#print axioms second_projection
#print axioms canonical_interval
#print axioms reconstruct_six
#print axioms box_secant

end MagicSquareCornerFiber
