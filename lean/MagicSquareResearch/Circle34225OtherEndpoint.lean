import MagicSquareResearch.Circle34225OtherAxis
import MagicSquareResearch.Circle34225OtherBoard
import MagicSquareResearch.Circle34225OtherSmall

/-! The complete primitive hypotenuse 34225 in either position of the integer board. -/
namespace Circle34225Other
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter MagicSquareCoupled

theorem axis : AxisRule := individual_of_small Descent.no_split (fun d _ _ => Descent.no_upper d)

theorem individual {z w : ℚ} (h : z^2+w^2=1) :
    corners (20064*w/34225) ↔ z=0 ∨ w=0 := by
  refine ⟨axis h,?_⟩
  rintro (rfl|rfl)
  · rcases sq_eq_one_iff.mp (by simpa using h : w^2=1) with e|e <;> rw [e] <;> norm_num [corners]
  · norm_num [corners]

theorem full_lifts {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (27727*z/34225) ∧ corners (20064*w/34225)) ↔ z=0 ∧ (w=1 ∨ w= -1) := by
  constructor
  · rintro ⟨hz,hw⟩
    rcases axis circle hw with e|e
    · exact ⟨e,sq_eq_one_iff.mp (by simpa [e] using circle : w^2=1)⟩
    · rcases sq_eq_one_iff.mp (by simpa [e] using circle : z^2=1) with h|h <;> norm_num [h,corners] at hz
  · rintro ⟨rfl,h|h⟩ <;> subst w <;> norm_num [corners]


theorem other_grid (T S : Triangle) {e : ℕ} (h : Other T ∨ Other S) (E : e^2=T.h*S.h) :
    (∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) ↔
      e=185 ∧ offsets (T.a*S.a) (T.b*S.b) := board_fiber axis T S h E

theorem grid_exact (T S : Triangle) {e : ℕ} (h : T.h=34225 ∨ S.h=34225) (E : e^2=T.h*S.h) :
    (∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) ↔
      e=185 ∧ (((Circle34225.Marked T ∨ Circle34225.Marked S) ∧ Circle34225.offsets (T.a*S.a) (T.b*S.b)) ∨
        ((Other T ∨ Other S) ∧ offsets (T.a*S.a) (T.b*S.b))) := by
  have split : (Circle34225.Marked T ∨ Circle34225.Marked S) ∨ (Other T ∨ Other S) := by
    rcases h with t|s
    · rcases marks T t with a|b <;> tauto
    · rcases marks S s with a|b <;> tauto
  constructor
  · intro sq; rcases split with t|s
    · obtain ⟨e,o⟩ := (Circle34225.grid_exact T S t E).mp sq
      exact ⟨e,Or.inl ⟨t,o⟩⟩
    · obtain ⟨e,o⟩ := (other_grid T S s E).mp sq
      exact ⟨e,Or.inr ⟨s,o⟩⟩
  · rintro ⟨e,⟨t,o⟩|⟨s,o⟩⟩
    · exact (Circle34225.grid_exact T S t E).mpr ⟨e,o⟩
    · exact (other_grid T S s E).mpr ⟨e,o⟩

theorem collision (T S : Triangle) {e : ℕ} (h : T.h=34225 ∨ S.h=34225) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    ¬(grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)).Injective2 := by
  rcases h with t|s
  · rcases marks T t with a|b
    · exact Circle34225.collision T S (Or.inl a) E sq
    · exact board_collision axis T S (Or.inl b) E sq
  · rcases marks S s with a|b
    · exact Circle34225.collision T S (Or.inr a) E sq
    · exact board_collision axis T S (Or.inr b) E sq

theorem axis_of_height (T S : Triangle) {e : ℕ} (h : T.h=34225) (E : e^2=T.h*S.h)
    (pa : Pair ((e:ℤ)^2) (T.a*S.a)) (pb : Pair ((e:ℤ)^2) (T.b*S.b)) : S.a=0 ∨ S.b=0 := by
  rcases marks T h with a|b
  · exact Circle34225.axis_of_board_tests Circle34225.axis T S a E pa pb
  · exact axis_of_board_tests axis T S b E pa pb

/-- An exact restriction on both primitive hypotenuses in the official problem. -/
theorem official_iff_away_from_34225 :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
    ∃ (e : ℕ) (T S : Triangle), T.h≠34225 ∧ S.h≠34225 ∧ e^2=T.h*S.h ∧
      T.a*S.a≠0 ∧ T.b*S.b≠0 ∧ Pair ((e:ℤ)^2) (T.a*S.a) ∧ Pair ((e:ℤ)^2) (T.b*S.b) := by
  rw [MagicSquareRationalParameters.official_iff_two_triangle_pairs]
  constructor
  · rintro ⟨e,T,S,E,an,bn,pa,pb⟩
    refine ⟨e,T,S,?_,?_,E,an,bn,pa,pb⟩
    · intro h
      rcases axis_of_height T S h E pa pb with z|z
      · exact an (by rw [z,mul_zero])
      · exact bn (by rw [z,mul_zero])
    · intro h
      rcases axis_of_height S T h (by simpa only [Nat.mul_comm S.h T.h] using E)
        (by simpa only [mul_comm S.a T.a] using pa) (by simpa only [mul_comm S.b T.b] using pb) with z|z
      · exact an (by rw [z,zero_mul])
      · exact bn (by rw [z,zero_mul])
  · rintro ⟨e,T,S,_,_,E,an,bn,pa,pb⟩
    exact ⟨e,T,S,E,an,bn,pa,pb⟩


theorem other_values (T S : Triangle) {e : ℕ} (h : Other T ∨ Other S) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    Finset.univ.image (fun p : Fin 3 × Fin 3 => grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) p.1 p.2)
      = {119^2,185^2,233^2} := by
  obtain ⟨rfl,o⟩ := (other_grid T S h E).mp sq
  rcases o with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rw [a,b] <;> decide +kernel

private def triangle (a b : ℤ) (h : ℕ) (pos : 0<h) (circ : a^2+b^2=(h:ℤ)^2) (cp : a.natAbs.Coprime b.natAbs) :
    Triangle := ⟨a,b,h,pos,circ,fun _p pp ⟨pa,pb⟩ =>
      pp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp pa) (Int.natCast_dvd.mp pb))⟩

/-- Each profile is realized with the marked triangle in the first position.
    Exchanging the two triangles preserves the board. -/
theorem profiles_realized (A B : ℤ) (h : offsets A B) :
    ∃ T S : Triangle, Other T ∧ 185^2=T.h*S.h ∧ T.a*S.a=A ∧ T.b*S.b=B ∧
      ∀ i j, PositiveSquare (grid (185^2) A B i j) := by
  have pair (a b : ℤ) (ca : a^2+b^2=(34225:ℤ)^2) (cop : a.natAbs.Coprime b.natAbs)
      (u v : ℤ) (ce : u^2+v^2=1) (cp : u.natAbs.Coprime v.natAbs)
      (leg : a.natAbs=20064 ∨ b.natAbs=20064) (A' : a*u=A) (B' : b*v=B) :
      ∃ T S : Triangle, Other T ∧ 185^2=T.h*S.h ∧ T.a*S.a=A ∧ T.b*S.b=B ∧
        ∀ i j, PositiveSquare (grid (185^2) A B i j) := by
    let T := triangle a b 34225 (by decide) ca cop
    let S := triangle u v 1 (by decide) (by simpa using ce) cp
    have mark : Other T := ⟨rfl,leg⟩
    have eq : 185^2=T.h*S.h := by change 185^2=34225*1; decide
    refine ⟨T,S,mark,eq,A',B',?_⟩
    have sq := (other_grid T S (Or.inl mark) eq).mpr ⟨rfl,by rw [show T.a*S.a=A from A',show T.b*S.b=B from B']; exact h⟩
    simpa only [Nat.cast_ofNat,show T.a*S.a=A from A',show T.b*S.b=B from B'] using sq
  rcases h with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩
  · apply pair 20064 27727 (by decide) (by decide) 1 0 <;> decide
  · apply pair 20064 27727 (by decide) (by decide) (-1) 0 <;> decide
  · apply pair 27727 20064 (by decide) (by decide) 0 1 <;> decide
  · apply pair 27727 20064 (by decide) (by decide) 0 (-1) <;> decide

/-- Every new profile occurs with the mark in the second position as well. -/
theorem profiles_realized_second (A B : ℤ) (h : offsets A B) :
    ∃ T S : Triangle, Other S ∧ 185^2=T.h*S.h ∧ T.a*S.a=A ∧ T.b*S.b=B ∧
      ∀ i j, PositiveSquare (grid (185^2) A B i j) := by
  obtain ⟨T,S,M,E,P,Q,sq⟩ := profiles_realized A B h
  exact ⟨S,T,M,by simpa only [Nat.mul_comm S.h T.h] using E,
    by simpa only [mul_comm S.a T.a] using P,by simpa only [mul_comm S.b T.b] using Q,sq⟩

end Circle34225Other
