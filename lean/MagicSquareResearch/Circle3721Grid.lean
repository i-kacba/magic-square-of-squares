import MagicSquareResearch.Circle3721Endpoint

/-! Exact positive-square grids on the primitive 3721 fiber, including collisions. -/
namespace Circle3721
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter

def offsets (a b : ℤ) : Prop :=
  ((a=1320 ∨ a= -1320) ∧ b=0) ∨ (a=0 ∧ (b=1320 ∨ b= -1320))

private theorem sq_of_natAbs {z : ℤ} {n : ℕ} (h : z.natAbs=n) : z^2=(n:ℤ)^2 := by
  rw [←h,Int.natCast_natAbs,sq_abs]

private theorem axis_unit (T : Triangle) (h : T.a=0 ∨ T.b=0) :
    T.h=1 ∧ T.a^2+T.b^2=1 := by
  have cop : T.a.natAbs.Coprime T.b.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp a b
    exact False.elim (T.primitive p hp ⟨Int.natCast_dvd.mpr a,Int.natCast_dvd.mpr b⟩)
  have H : T.a^2+T.b^2=1 := by
    rcases h with z|z
    · have b : T.b.natAbs=1 := by simpa [z] using cop
      simpa only [z,zero_pow (by decide : 2≠0),zero_add,Nat.cast_one,one_pow] using sq_of_natAbs b
    · have a : T.a.natAbs=1 := by simpa [z] using cop
      simpa only [z,zero_pow (by decide : 2≠0),add_zero,Nat.cast_one,one_pow] using sq_of_natAbs a
  have C := T.circle
  have hp : (0:ℤ)<T.h := by exact_mod_cast T.pos
  have one : (T.h:ℤ)=1 := by nlinarith only [H,C,hp]
  exact ⟨by exact_mod_cast one,H⟩

private theorem offset_of_unit {a b v : ℤ} (circ : a^2+b^2=3721^2)
    (legs : a.natAbs=1320 ∨ b.natAbs=1320) (unit : v^2=1)
    (p : Pair (3721:ℤ) (a*v)) : a*v=1320 ∨ a*v= -1320 := by
  have sq {z : ℤ} (hz : z.natAbs=1320) : z^2=1320^2 := by
    exact sq_of_natAbs hz
  rcases legs with h|h
  · exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [mul_pow,unit,mul_one,sq h])
  · have H : (a*v)^2=3479^2 := by rw [mul_pow,unit,mul_one]; linarith only [circ,sq h]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ H with z|z <;> rw [z] at p <;> exfalso <;>
      revert p <;> unfold Pair <;> decide +kernel

private theorem grid_first (T S : Triangle) {e : ℕ} (ht : T.h=3721)
    (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    e=61 ∧ offsets (T.a*S.a) (T.b*S.b) := by
  obtain ⟨pa,pb⟩ := corner_pairs _ _ _ sq
  have axis := axis_of_board_tests points3721 T S ht E pa pb
  obtain ⟨one,H⟩ := axis_unit S axis
  have ee : e^2=61^2 := by simpa [ht,one] using E
  have he : e=61 := by simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt ee
  subst e
  have C := T.circle
  rw [ht] at C
  have L := leg_of_hypotenuse T ht
  refine ⟨rfl,?_⟩
  rcases axis with az|bz
  · exact Or.inr ⟨by rw [az,mul_zero],offset_of_unit (by rw [add_comm]; exact C) L.symm
      (by simpa [az] using H) pb⟩
  · exact Or.inl ⟨offset_of_unit C L (by simpa [bz] using H) pa,by rw [bz,mul_zero]⟩

private theorem of_offsets {a b : ℤ} (h : offsets a b) :
    ∀ i j, PositiveSquare (grid (61^2) a b i j) := by
  rintro i j
  rcases h with ⟨h|h,rfl⟩|⟨rfl,h|h⟩ <;> rw [h] <;> fin_cases i <;> fin_cases j <;>
    first | exact ⟨by decide,49,by decide⟩ | exact ⟨by decide,61,by decide⟩ |
      exact ⟨by decide,71,by decide⟩

theorem board_fiber (T S : Triangle) {e : ℕ} (h : T.h=3721 ∨ S.h=3721) (E : e^2=T.h*S.h) :
    (∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) ↔
      e=61 ∧ offsets (T.a*S.a) (T.b*S.b) := by
  constructor
  · intro sq
    rcases h with ht|hs
    · exact grid_first T S ht E sq
    · simpa only [mul_comm S.a T.a,mul_comm S.b T.b] using grid_first S T hs
        (by simpa only [Nat.mul_comm S.h T.h] using E)
        (by simpa only [mul_comm S.a T.a,mul_comm S.b T.b] using sq)
  · rintro ⟨rfl,p⟩
    exact of_offsets p

#print axioms board_fiber
end Circle3721
