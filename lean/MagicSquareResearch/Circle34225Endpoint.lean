import MagicSquareResearch.Circle34225Board
import MagicSquareResearch.Circle34225Small
import MagicSquareResearch.Circle34225Secondary

/-! Unconditional simultaneous parameters and the marked fiber of the integer board. -/
namespace Circle34225
open MagicSquareCoupled MagicSquareCircleVariableSplit

theorem small_points : SmallPoints := Descent.small_cubics

theorem axis : AxisRule := fun c h => individual_of_small small_points c h

theorem individual_exact {z w : ℚ} (circle : z^2+w^2=1) :
    corners (31824*w/34225) ↔ z=0 ∨ w=0 := by
  refine ⟨axis circle,?_⟩
  rintro (rfl|rfl)
  · rcases sq_eq_one_iff.mp (by simpa using circle : w^2=1) with h|h <;> rw [h] <;> norm_num [corners]
  · norm_num [corners]

theorem full_exact {z w : ℚ} (h : z^2+w^2=1) :
    (corners (12593*z/34225) ∧ corners (31824*w/34225)) ↔ z=0 ∧ (w=1 ∨ w= -1) :=
  full_lifts axis h

/-- Valid for every nonzero twist, including representatives with square factors. -/
theorem joint_boundary {m n d : ℤ} (cp : IsCoprime m n) (dn : d≠0) (j : Joint d m n) :
    off m n=0 ∨ quartic (4:ℤ) 13 m n*partner 4 13 m n=0 := by
  have hn : ht (m:ℚ) n≠0 := by
    intro z
    have H := sq_eq_zero_iff.mp z
    have M : m=0 := by exact_mod_cast (show (m:ℚ)=0 by nlinarith only [H,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)])
    have N : n=0 := by exact_mod_cast (show (n:ℚ)=0 by nlinarith only [H,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)])
    obtain ⟨a,b,e⟩ := cp
    simp [M,N] at e
  let w := 34225*4*off (m:ℚ) n/(31824*ht (m:ℚ) n)
  have W : ((31824/34225:ℚ)*w)*ht (m:ℚ) n=4*off (m:ℚ) n := by dsimp [w]; field_simp [hn]
  obtain ⟨z,c⟩ := circle_of_joint hn W dn j
  have corner : corners (31824*w/34225) := (corners_iff_parameter _).mpr
    ⟨m,n,cp,by rw [show 31824*w/34225=(31824/34225)*w by ring]; exact W⟩
  rcases axis c corner with zero|zero
  · right
    have H := cover_equation (u:=4) (v:=13) (by norm_num [ht,off] : (31824/34225:ℚ)*ht 4 13=4*off 4 13) W c
    simp only [zero,zero_mul,zero_pow (by decide : 2≠0)] at H
    unfold partner quartic at H ⊢
    exact_mod_cast H
  · left
    rw [zero,mul_zero,zero_mul] at W
    have H : off (m:ℚ) n=0 := by linarith only [W]
    unfold off at H ⊢
    exact_mod_cast H

open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter

theorem grid_exact (T S : Triangle) {e : ℕ} (h : Marked T ∨ Marked S) (E : e^2=T.h*S.h) :
    (∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) ↔
      e=185 ∧ offsets (T.a*S.a) (T.b*S.b) := board_fiber axis T S h E

theorem collision (T S : Triangle) {e : ℕ} (h : Marked T ∨ Marked S) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    ¬(grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)).Injective2 := board_collision axis T S h E sq

/-- An exact restriction on both primitive hypotenuses in the official problem. -/
theorem official_iff_away_from_marked :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
    ∃ (e : ℕ) (T S : Triangle), ¬Marked T ∧ ¬Marked S ∧ e^2=T.h*S.h ∧
      T.a*S.a≠0 ∧ T.b*S.b≠0 ∧ Pair ((e:ℤ)^2) (T.a*S.a) ∧ Pair ((e:ℤ)^2) (T.b*S.b) := by
  rw [MagicSquareRationalParameters.official_iff_two_triangle_pairs]
  constructor
  · rintro ⟨e,T,S,E,an,bn,pa,pb⟩
    refine ⟨e,T,S,?_,?_,E,an,bn,pa,pb⟩
    · intro h
      rcases axis_of_board_tests axis T S h E pa pb with z|z
      · exact an (by rw [z,mul_zero])
      · exact bn (by rw [z,mul_zero])
    · intro h
      rcases axis_of_board_tests axis S T h (by simpa only [Nat.mul_comm S.h T.h] using E)
        (by simpa only [mul_comm S.a T.a] using pa) (by simpa only [mul_comm S.b T.b] using pb) with z|z
      · exact an (by rw [z,zero_mul])
      · exact bn (by rw [z,zero_mul])
  · rintro ⟨e,T,S,_,_,E,an,bn,pa,pb⟩
    exact ⟨e,T,S,E,an,bn,pa,pb⟩

/-- The three actual entries of each admissible board, independently of its orientation. -/
theorem board_values (T S : Triangle) {e : ℕ} (h : Marked T ∨ Marked S) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    Finset.univ.image (fun p : Fin 3 × Fin 3 => grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) p.1 p.2)
      = {49^2,185^2,257^2} := by
  obtain ⟨rfl,o⟩ := (grid_exact T S h E).mp sq
  rcases o with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rw [a,b] <;> decide +kernel

private def triangle (a b : ℤ) (h : ℕ) (pos : 0<h) (circ : a^2+b^2=(h:ℤ)^2) (cp : a.natAbs.Coprime b.natAbs) :
    Triangle := ⟨a,b,h,pos,circ,fun _p pp ⟨pa,pb⟩ =>
      pp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp pa) (Int.natCast_dvd.mp pb))⟩

/-- Each profile is realized with the marked triangle in the first position.
    Exchanging the two triangles preserves the board. -/
theorem profiles_realized (A B : ℤ) (h : offsets A B) :
    ∃ T S : Triangle, Marked T ∧ 185^2=T.h*S.h ∧ T.a*S.a=A ∧ T.b*S.b=B ∧
      ∀ i j, PositiveSquare (grid (185^2) A B i j) := by
  have pair (a b : ℤ) (ca : a^2+b^2=(34225:ℤ)^2) (cop : a.natAbs.Coprime b.natAbs)
      (u v : ℤ) (ce : u^2+v^2=1) (cp : u.natAbs.Coprime v.natAbs)
      (leg : a.natAbs=31824 ∨ b.natAbs=31824) (A' : a*u=A) (B' : b*v=B) :
      ∃ T S : Triangle, Marked T ∧ 185^2=T.h*S.h ∧ T.a*S.a=A ∧ T.b*S.b=B ∧
        ∀ i j, PositiveSquare (grid (185^2) A B i j) := by
    let T := triangle a b 34225 (by decide) ca cop
    let S := triangle u v 1 (by decide) (by simpa using ce) cp
    have mark : Marked T := ⟨rfl,leg⟩
    have eq : 185^2=T.h*S.h := by change 185^2=34225*1; decide
    refine ⟨T,S,mark,eq,A',B',?_⟩
    have sq := (grid_exact T S (Or.inl mark) eq).mpr ⟨rfl,by rw [show T.a*S.a=A from A',show T.b*S.b=B from B']; exact h⟩
    simpa only [Nat.cast_ofNat,show T.a*S.a=A from A',show T.b*S.b=B from B'] using sq
  rcases h with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩
  · apply pair 31824 12593 (by decide) (by decide) 1 0 <;> decide
  · apply pair 31824 12593 (by decide) (by decide) (-1) 0 <;> decide
  · apply pair 12593 31824 (by decide) (by decide) 0 1 <;> decide
  · apply pair 12593 31824 (by decide) (by decide) 0 (-1) <;> decide

end Circle34225
