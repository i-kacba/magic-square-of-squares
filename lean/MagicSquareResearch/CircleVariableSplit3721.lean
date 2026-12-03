import MagicSquareResearch.CircleVariableSplitCriterion
import MagicSquareResearch.Circle289TwistChart

/-! Reduction of the 3721 fiber to the two explicitly displayed elliptic curves. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

def Points3721 : Prop := ∀ d x y : ℚ, (d= -1 ∨ d= -71) →
  y^2=x*(x-3600*d)*(x-3721*d) → y≠0 → d= -1 ∧ (x=3660 ∨ x= -3660)

theorem classes3721 {d : ℤ} (sf : Squarefree d)
    (dv : d.natAbs ∣ (support (5:ℤ) 6).natAbs)
    (dy : (d:ZMod 8)=1 ∨ (d:ZMod 8)= -1) (fi : (d:ZMod 5)=1 ∨ (d:ZMod 5)= -1) :
    d=1 ∨ d= -1 ∨ d=71 ∨ d= -71 := by
  have dv' : d.natAbs ∣ [7,61,71].prod := (Int.squarefree_natAbs.mpr sf |>.dvd_pow_iff_dvd
    (by decide : (2:ℕ)≠0)).mp (dv.trans (by decide +kernel))
  have mem := MagicSquareCircle289Twist.mem_products (by decide +kernel : ∀ p ∈ [7,61,71], Nat.Prime p) dv'
  have tab : ∀ k ∈ MagicSquareCircle289Twist.products [7,61,71], ∀ z ∈ [(k:ℤ),-(k:ℤ)],
      ((z:ZMod 8)=1 ∨ (z:ZMod 8)= -1) → ((z:ZMod 5)=1 ∨ (z:ZMod 5)= -1) →
        z=1 ∨ z= -1 ∨ z=71 ∨ z= -71 := by
    decide +kernel
  have hz : d ∈ [(d.natAbs:ℤ),-(d.natAbs:ℤ)] := by
    rw [Int.natCast_natAbs]
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rcases le_or_gt 0 d with H|H
    · exact Or.inl (abs_of_nonneg H).symm
    · exact Or.inr (by rw [abs_of_neg H,neg_neg])
  exact tab _ mem d hz dy fi

theorem covers3721 (points : Points3721) : CoversAxes 5 6 := by
  intro d sf dv dy fi
  have one : AxisCurve 5 6 (-1) := by
    intro x y eq yn
    have H := (points (-1) x y (Or.inl rfl) (by convert eq using 1; ring) yn).2
    rcases H with h|h
    · exact Or.inr (Or.inl (by rw [h]; norm_num))
    · exact Or.inl (by rw [h]; norm_num)
  have last : AxisCurve 5 6 (-71) := by
    intro x y eq yn
    have H := (points (-71) x y (Or.inr rfl) (by convert eq using 1; ring) yn).1
    norm_num at H
  rcases classes3721 sf dv dy (fi (by decide)) with e|e|e|e <;> subst d
  · right; exact one
  · left; exact one
  · right; exact last
  · left; exact last

theorem individual3721_of_points (points : Points3721) {z w : ℚ} (circle : z^2+w^2=1) :
    corners (1320*w/3721) ↔ z=0 ∨ w=0 := by
  have eq : (1320:ℚ)*w/3721=(1320/3721)*w := by ring
  rw [eq]
  exact individual_of_axis_curves (Int.isCoprime_iff_gcd_eq_one.mpr (by decide) : IsCoprime (5:ℤ) 6)
    (by decide) (by norm_num [ht,off]) (by norm_num [off]) (covers3721 points) circle

theorem full3721_of_points (points : Points3721) {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (3479*z/3721) ∧ corners (1320*w/3721)) ↔ z=0 ∧ (w=1 ∨ w= -1) := by
  constructor
  · rintro ⟨hz,hw⟩
    rcases (individual3721_of_points points circle).mp hw with e|e
    · exact ⟨e,sq_eq_one_iff.mp (by simpa [e] using circle : w^2=1)⟩
    · have hp : z^2=1 := by simpa [e] using circle
      rcases sq_eq_one_iff.mp hp with h|h <;> norm_num [h,corners] at hz
  · rintro ⟨rfl,h|h⟩ <;> subst w <;> norm_num [corners]

#print axioms classes3721
#print axioms covers3721
#print axioms individual3721_of_points
#print axioms full3721_of_points
end MagicSquareCircleVariableSplit
