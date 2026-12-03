import MagicSquareResearch.Circle3721Classes
import MagicSquareResearch.Circle3721Dyadic
import MagicSquareResearch.Circle3721Board

/-! Terminating descent on the isogenous pair and unconditional endpoints on the original fiber. -/
namespace Circle3721

theorem no_split {d : ℚ} (hd : Allowed d) (x : ℚ) : ¬ Split d x :=
  no_split_of_predecessor hd (fun _ hx => predecessor_of_classes upper_classes hd hx) x

theorem points3721 : MagicSquareCircleVariableSplit.Points3721 :=
  points_of_no_split (fun _ x hd => no_split hd x)

/-- Complete affine lists. The projective cubic has its usual single point at infinity. -/
theorem affine_points {d x y : ℚ} (hd : d= -1 ∨ d= -71) :
    y^2=x*(x-3600*d)*(x-3721*d) ↔
    (y=0 ∧ (x=0 ∨ x=3600*d ∨ x=3721*d)) ∨
    (d= -1 ∧ ((x=3660 ∧ (y=442860 ∨ y= -442860)) ∨
               (x= -3660 ∧ (y=3660 ∨ y= -3660)))) := by
  constructor
  · intro H
    by_cases zero : y=0
    · left; refine ⟨zero,?_⟩
      rw [zero,zero_pow (by decide : 2≠0),eq_comm] at H
      rcases mul_eq_zero.mp H with f|g
      · rcases mul_eq_zero.mp f with f|g
        · exact Or.inl f
        · exact Or.inr (Or.inl (sub_eq_zero.mp g))
      · exact Or.inr (Or.inr (sub_eq_zero.mp g))
    · obtain ⟨rfl,hx⟩ := points3721 d x y hd H zero
      right; refine ⟨rfl,?_⟩
      rcases hx with rfl|rfl
      · exact Or.inl ⟨rfl,eq_or_eq_neg_of_sq_eq_sq y 442860 (by norm_num at H ⊢; exact H)⟩
      · exact Or.inr ⟨rfl,eq_or_eq_neg_of_sq_eq_sq y 3660 (by norm_num at H ⊢; exact H)⟩
  · rintro (⟨rfl,h|h|h⟩|⟨rfl,⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩)
    all_goals first | (rw [h]; ring) | norm_num

open MagicSquareCoupled

theorem individual {z w : ℚ} (circle : z^2+w^2=1) :
    corners (1320*w/3721) ↔ z=0 ∨ w=0 :=
  MagicSquareCircleVariableSplit.individual3721_of_points points3721 circle

theorem full_lifts {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (3479*z/3721) ∧ corners (1320*w/3721)) ↔ z=0 ∧ (w=1 ∨ w= -1) :=
  MagicSquareCircleVariableSplit.full3721_of_points points3721 circle

open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter

theorem board_collision (T S : Triangle) {e : ℕ} (h : T.h=3721 ∨ S.h=3721)
    (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    ¬(grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)).Injective2 :=
  board_collision_of_points points3721 T S h E sq

/-- An exact restriction on both primitive hypotenuses in the official problem. -/
theorem official_iff_away_from_3721 :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
    ∃ (e : ℕ) (T S : Triangle), T.h≠3721 ∧ S.h≠3721 ∧ e^2=T.h*S.h ∧
      T.a*S.a≠0 ∧ T.b*S.b≠0 ∧ Pair ((e:ℤ)^2) (T.a*S.a) ∧ Pair ((e:ℤ)^2) (T.b*S.b) := by
  rw [MagicSquareRationalParameters.official_iff_two_triangle_pairs]
  constructor
  · rintro ⟨e,T,S,E,an,bn,pa,pb⟩
    refine ⟨e,T,S,?_,?_,E,an,bn,pa,pb⟩
    · intro h
      rcases axis_of_board_tests points3721 T S h E pa pb with z|z
      · exact an (by rw [z,mul_zero])
      · exact bn (by rw [z,mul_zero])
    · intro h
      rcases axis_of_board_tests points3721 S T h (by simpa only [Nat.mul_comm S.h T.h] using E)
        (by simpa only [mul_comm S.a T.a] using pa) (by simpa only [mul_comm S.b T.b] using pb) with z|z
      · exact an (by rw [z,zero_mul])
      · exact bn (by rw [z,zero_mul])
  · rintro ⟨e,T,S,_,_,E,an,bn,pa,pb⟩
    exact ⟨e,T,S,E,an,bn,pa,pb⟩

#print axioms board_collision
#print axioms official_iff_away_from_3721
#print axioms affine_points
#print axioms points3721
#print axioms individual
#print axioms full_lifts
end Circle3721
