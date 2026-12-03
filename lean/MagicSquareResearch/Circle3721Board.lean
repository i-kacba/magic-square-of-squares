import MagicSquareResearch.CircleVariableSplit3721
import MagicSquareResearch.RationalCornerTests

/-! Any actual triangle presentation with primitive hypotenuse 3721 has a repeated board entry. -/
namespace Circle3721
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCoupled MagicSquareCenter
open MagicSquareCircleVariableSplit (Points3721 individual3721_of_points)

theorem leg_of_hypotenuse (T : Triangle) (h : T.h=3721) :
    T.a.natAbs=1320 ∨ T.b.natAbs=1320 := by
  let A := T.a.natAbs
  let B := T.b.natAbs
  have H := T.circle
  rw [h] at H
  have HN : A^2+B^2=3721^2 := by
    exact_mod_cast (show (A:ℤ)^2+(B:ℤ)^2=3721^2 by simpa [A,B,Int.natCast_natAbs,sq_abs] using H)
  have bound : A<3722 := by nlinarith only [HN,Nat.zero_le (B^2)]
  have rad : 3721^2-A^2=B^2 := by omega
  have rt : (3721^2-A^2).sqrt=B := by rw [rad,Nat.sqrt_eq']
  have prim : ¬(61∣A ∧ 61∣B) := fun ⟨p,q⟩ =>
    T.primitive 61 (by decide) ⟨Int.natCast_dvd.mpr p,Int.natCast_dvd.mpr q⟩
  have tab : ∀ i : Fin 62, ∀ j : Fin 61, let a := i.val*61+j.val
      let b := (3721^2-a^2).sqrt
      a^2+b^2=3721^2 → ¬(61∣a ∧ 61∣b) → a=1320 ∨ b=1320 := by decide +kernel
  have t := tab ⟨A/61,by omega⟩ ⟨A%61,by omega⟩
  dsimp only at t
  rw [show A/61*61+A%61=A by omega,rt] at t
  exact t HN prim

private theorem normalize_pair {e : ℕ} (he : e≠0) {a : ℤ} (sq : Pair ((e:ℤ)^2) a) :
    corners ((a:ℚ)/(e:ℚ)^2) := by
  obtain ⟨p,hp⟩ := sq.1.exists_sq
  obtain ⟨q,hq⟩ := sq.2.exists_sq
  have P : (e:ℚ)^2+a=(p:ℚ)^2 := by exact_mod_cast hp
  have Q : (e:ℚ)^2-a=(q:ℚ)^2 := by exact_mod_cast hq
  have ne : (e:ℚ)≠0 := by exact_mod_cast he
  constructor
  · refine (isSquare_iff_exists_sq _).mpr ⟨q/e,?_⟩
    rw [div_pow]; field_simp [ne]; linear_combination Q
  · refine (isSquare_iff_exists_sq _).mpr ⟨p/e,?_⟩
    rw [div_pow]; field_simp [ne]; linear_combination P

theorem axis_of_board_tests (points : Points3721) (T S : Triangle) {e : ℕ}
    (ht : T.h=3721) (E : e^2=T.h*S.h)
    (pa : Pair ((e:ℤ)^2) (T.a*S.a)) (pb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    S.a=0 ∨ S.b=0 := by
  have en : e≠0 := fun h => (Nat.mul_pos T.pos S.pos).ne' (by simpa [h] using E.symm)
  let z := (S.a:ℚ)/S.h
  let w := (S.b:ℚ)/S.h
  have sn : (S.h:ℚ)≠0 := by exact_mod_cast S.pos.ne'
  have circle : z^2+w^2=1 := by
    dsimp [z,w]; rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ sn),one_mul]
    exact_mod_cast S.circle
  have ee : (e:ℚ)^2=3721*(S.h:ℚ) := by rw [ht] at E; exact_mod_cast E
  have normalize {a c : ℤ} (h : a.natAbs=1320) (p : Pair ((e:ℤ)^2) (a*c)) :
      corners (1320*((c:ℚ)/S.h)/3721) := by
    have hc := normalize_pair en p
    have sq : (a:ℤ)^2=1320^2 := by
      have hh := congrArg (fun t : ℕ => (t:ℤ)^2) h
      simpa [Int.natCast_natAbs,sq_abs] using hh
    let t := 1320*((c:ℚ)/S.h)/3721
    have base : (1320*(c:ℚ))/(e:ℚ)^2=t := by dsimp [t]; rw [ee]; ring
    rcases eq_or_eq_neg_of_sq_eq_sq a 1320 sq with ep|em
    · simpa only [ep,Int.cast_mul,Int.cast_ofNat,base] using hc
    · have neg : ((a*c:ℤ):ℚ)/(e:ℚ)^2= -t := by rw [em]; push_cast; linear_combination -base
      rw [neg] at hc
      simpa [corners,sub_eq_add_neg] using And.intro hc.2 hc.1
  have finish : z=0 ∨ w=0 → S.a=0 ∨ S.b=0 := by
    rintro (Z|W)
    · left; exact_mod_cast ((div_eq_zero_iff.mp Z).resolve_right sn)
    · right; exact_mod_cast ((div_eq_zero_iff.mp W).resolve_right sn)
  apply finish
  rcases leg_of_hypotenuse T ht with a|b
  · exact ((individual3721_of_points points (by linarith only [circle] : w^2+z^2=1)).mp (normalize a pa)).symm
  · exact (individual3721_of_points points circle).mp (normalize b pb)

theorem corner_pairs (m a b : ℤ) (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    Pair m a ∧ Pair m b := by
  have cell (i j : Fin 3) : IsSquare (grid m a b i j) := by
    obtain ⟨_,r,h⟩ := sq i j
    exact ⟨r,by simpa [pow_two] using h⟩
  exact ⟨⟨by simpa [grid] using cell 0 0,by simpa [grid] using cell 2 2⟩,
    ⟨by simpa [grid] using cell 0 2,by simpa [grid] using cell 2 0⟩⟩

theorem board_collision_of_points (points : Points3721) (T S : Triangle) {e : ℕ}
    (hyp : T.h=3721 ∨ S.h=3721) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    ¬(grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)).Injective2 := by
  obtain ⟨pa,pb⟩ := corner_pairs _ _ _ sq
  have zero : T.a*S.a=0 ∨ T.b*S.b=0 := by
    rcases hyp with h|h
    · rcases axis_of_board_tests points T S h E pa pb with z|z <;> simp [z]
    · have H := axis_of_board_tests points S T h (by simpa [Nat.mul_comm] using E)
          (by simpa only [mul_comm S.a T.a] using pa) (by simpa only [mul_comm S.b T.b] using pb)
      rcases H with z|z <;> simp [z]
  intro inj
  rcases zero with z|z
  · have H := inj (a₁:=(0:Fin 3)) (b₁:=0) (a₂:=1) (b₂:=1) (by simp [grid,z])
    exact (by decide : (0:Fin 3)≠1) H.1
  · have H := inj (a₁:=(0:Fin 3)) (b₁:=2) (a₂:=1) (b₂:=1) (by simp [grid,z])
    exact (by decide : (0:Fin 3)≠1) H.1

end Circle3721
