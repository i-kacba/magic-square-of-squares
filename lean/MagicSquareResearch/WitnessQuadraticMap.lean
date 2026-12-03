
import MagicSquareResearch.WitnessFiveRoot

/-! A common quadratic in the signed input roots of two corner pairs. -/

namespace MagicSquares.Witness.QuadraticMap

open FiveRoot (shift_equation)

def gap (a k : ℚ) : ℚ := a*(a+k)

def pairD (a b k : ℚ) : ℚ := gap a k+gap b k
def pairE (a b k : ℚ) : ℚ := (gap a k)^2+(gap b k)^2

theorem translate (t a u v : ℚ) :
    (t+a)^2+u*(t+a)+v=(t^2+u*t+v)+gap a (u+2*t) := by
  unfold gap
  ring

theorem pair_formula (a b k : ℚ) :
    pairD a b k = a^2+b^2+(a+b)*k ∧
    pairE a b k = a^4+b^4+2*(a^3+b^3)*k+(a^2+b^2)*k^2 := by
  unfold pairD pairE gap
  constructor <;> ring

theorem pair_positive {a b k : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    0 < pairE a b k := by
  unfold pairE
  by_cases hg : gap a k = 0
  · have hk : a+k=0 := (mul_eq_zero.mp (show a*(a+k)=0 from hg)).resolve_left ha
    have hg' : gap b k ≠ 0 := by
      intro hz
      have hk' : b+k=0 := (mul_eq_zero.mp (show b*(b+k)=0 from hz)).resolve_left hb
      exact hab (by linarith)
    rw [hg, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
    exact sq_pos_of_ne_zero hg'
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hg) (sq_nonneg _)

theorem pair_equation (a b k w : ℚ) :
    (w+gap a k)^2+(w+gap b k)^2=2*w^2 ↔
      2*w*pairD a b k+pairE a b k=0 := by
  simpa [pairD,pairE,add_assoc] using shift_equation w (gap a k) (gap b k)

theorem zero_pivot_impossible {a b k w : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hD : pairD a b k = 0) :
    (w+gap a k)^2+(w+gap b k)^2 ≠ 2*w^2 := by
  intro h
  have he : 2*w*pairD a b k+pairE a b k=0 := (pair_equation a b k w).mp h
  rw [hD, mul_zero, zero_add] at he
  exact (pair_positive ha hb hab).ne' he

/-- After choosing a nonzero pivot, the cubic cross product is sufficient. -/
theorem eliminates (a b d e k : ℚ) (hp : pairD a b k ≠ 0) :
    (∃ w : ℚ, (w+gap a k)^2+(w+gap b k)^2=2*w^2 ∧
              (w+gap d k)^2+(w+gap e k)^2=2*w^2) ↔
      pairE a b k*pairD d e k-pairE d e k*pairD a b k=0 := by
  simp only [pair_equation]
  constructor
  · rintro ⟨w,H,K⟩
    linear_combination pairD d e k*H-pairD a b k*K
  · intro H
    let w := -pairE a b k/(2*pairD a b k)
    have hw : 2*w*pairD a b k = -pairE a b k := by
      calc
        2*w*pairD a b k = w*(2*pairD a b k) := by ring
        _ = -pairE a b k := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hp)
    refine ⟨w, by linarith only [hw], ?_⟩
    apply (mul_eq_zero.mp ?_).resolve_right hp
    linear_combination pairD d e k*hw-H

/-- The constant part and the pole residue recover the sum of a pair once
the common value of (a²+b²)/(a+b) is fixed. -/
theorem pair_invariant_separates (q s t : ℚ) (hs : s ≠ q) (ht : s ≠ 2*q)
    (hconst : -s^2+3*q*s-q^2 = -t^2+3*q*t-q^2)
    (hres : (s-q)^2*(2*q-s) = (t-q)^2*(2*q-t)) :
    s=t := by
  have hh : (s-t)*(3*q-s-t)=0 := by linear_combination hconst
  rcases mul_eq_zero.mp hh with h | h
  · exact sub_eq_zero.mp h
  · have he : t=3*q-s := by linarith
    rw [he] at hres
    have hf : ((s-q)*(2*q-s))*(2*s-3*q)=0 := by linear_combination hres
    have hn : (s-q)*(2*q-s) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr ht.symm)
    have hv := (mul_eq_zero.mp hf).resolve_left hn
    linarith

theorem quotient_shape (a b k q : ℚ) (hq : (a+b)*q=a^2+b^2) :
    let s := a+b
    pairE a b k = pairD a b k*(q*k-s^2+3*q*s-q^2) +
      s*(s-q)^2*(2*q-s)/2 := by
  dsimp only
  have h3 : 2*(a^3+b^3)=(a+b)*(-(a+b)^2+3*q*(a+b)) := by
    linear_combination -3*(a+b)*hq
  have hp : 2*a*b=(a+b)^2-(a+b)*q := by
    linear_combination hq
  have h4 : a^4+b^4=((a+b)*q)^2-((a+b)^2-(a+b)*q)^2/2 := by
    calc
      a^4+b^4=(a^2+b^2)^2-(2*a*b)^2/2 := by ring
      _ = _ := by rw [← hq, hp]
  rw [(pair_formula a b k).1, (pair_formula a b k).2, h3, h4, ← hq]
  ring

theorem symmetric_pair (a k : ℚ) :
    pairE a (-a) k = pairD a (-a) k*(a^2+k^2) := by
  unfold pairD pairE gap
  ring

def bremnerT (s : ℚ) : ℚ := s^2+(28/13)*s+7102175

def bremnerSquare (s : ℚ) : ℚ := (bremnerT s/bremnerT 425)^2

def bremnerGrid : Fin 3 → Fin 3 → ℚ :=
  FiveRoot.grid 1 (bremnerSquare (-289)) (bremnerSquare (-565))

theorem bremner_control :
    bremnerT 425 ≠ 0 ∧ (∀ i j, 0 < bremnerGrid i j) ∧ bremnerGrid.Injective2 ∧
    bremnerGrid 2 2=bremnerSquare 527 ∧ bremnerGrid 2 0=bremnerSquare 205 ∧
    ¬ IsSquare (bremnerGrid 0 1) ∧ ¬ IsSquare (bremnerGrid 1 0) ∧
    ¬ IsSquare (bremnerGrid 1 2) ∧ ¬ IsSquare (bremnerGrid 2 1) := by
  unfold Function.Injective2
  decide +kernel

theorem bremner_control_lines : FiveRoot.Lines bremnerGrid 3 := by
  simpa only [bremnerGrid, mul_one] using
    FiveRoot.completed_lines 1 (bremnerSquare (-289)) (bremnerSquare (-565))

def constructedT (s : ℚ) : ℚ := s^2-46*s+571/2

def constructedGrid : Fin 3 → Fin 3 → ℚ :=
  ![![82369,78481,156025], ![179281,105625,31969], ![55225,132769,128881]]

theorem constructed_control :
    constructedGrid 1 1=(2*constructedT 32)^2 ∧
    constructedGrid 0 0=(2*constructedT 33)^2 ∧
    constructedGrid 2 2=(2*constructedT 31)^2 ∧
    constructedGrid 0 2=(2*constructedT 2)^2 ∧
    constructedGrid 2 0=(2*constructedT 4)^2 ∧
    (∀ i j, 0 < constructedGrid i j) ∧ constructedGrid.Injective2 ∧
    FiveRoot.Lines constructedGrid 316875 ∧
    ¬ IsSquare (constructedGrid 0 1) ∧ ¬ IsSquare (constructedGrid 1 0) ∧
    ¬ IsSquare (constructedGrid 1 2) ∧ ¬ IsSquare (constructedGrid 2 1) := by
  unfold Function.Injective2 FiveRoot.Lines
  decide +kernel

#print axioms bremner_control
#print axioms bremner_control_lines
#print axioms constructed_control
#print axioms quotient_shape
#print axioms symmetric_pair
#print axioms translate
#print axioms pair_formula
#print axioms pair_positive
#print axioms zero_pivot_impossible
#print axioms eliminates
#print axioms pair_invariant_separates

end MagicSquares.Witness.QuadraticMap
