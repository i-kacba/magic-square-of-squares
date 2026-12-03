import MagicSquareResearch.Circle34225OtherLegs

/-! Full integer boards with the marked triangle in either position. -/
namespace Circle34225Other
open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareCenter MagicSquareCoupled

def AxisRule : Prop := ∀ {z w : ℚ}, z^2+w^2=1 → corners (20064*w/34225) → z=0 ∨ w=0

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

theorem axis_of_board_tests (points : AxisRule) (T S : Triangle) {e : ℕ}
    (mark : Other T) (E : e^2=T.h*S.h)
    (pa : Pair ((e:ℤ)^2) (T.a*S.a)) (pb : Pair ((e:ℤ)^2) (T.b*S.b)) :
    S.a=0 ∨ S.b=0 := by
  obtain ⟨ht,legs⟩ := mark
  have en : e≠0 := fun h => (Nat.mul_pos T.pos S.pos).ne' (by simpa [h] using E.symm)
  let z := (S.a:ℚ)/S.h
  let w := (S.b:ℚ)/S.h
  have sn : (S.h:ℚ)≠0 := by exact_mod_cast S.pos.ne'
  have circle : z^2+w^2=1 := by
    dsimp [z,w]; rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ sn),one_mul]
    exact_mod_cast S.circle
  have ee : (e:ℚ)^2=34225*(S.h:ℚ) := by rw [ht] at E; exact_mod_cast E
  have normalize {a c : ℤ} (h : a.natAbs=20064) (p : Pair ((e:ℤ)^2) (a*c)) :
      corners (20064*((c:ℚ)/S.h)/34225) := by
    have hc := normalize_pair en p
    have sq : (a:ℤ)^2=20064^2 := by
      have hh := congrArg (fun t : ℕ => (t:ℤ)^2) h
      simpa [Int.natCast_natAbs,sq_abs] using hh
    let t := 20064*((c:ℚ)/S.h)/34225
    have base : (20064*(c:ℚ))/(e:ℚ)^2=t := by dsimp [t]; rw [ee]; ring
    rcases eq_or_eq_neg_of_sq_eq_sq a 20064 sq with ep|em
    · simpa only [ep,Int.cast_mul,Int.cast_ofNat,base] using hc
    · have neg : ((a*c:ℤ):ℚ)/(e:ℚ)^2= -t := by rw [em]; push_cast; linear_combination -base
      rw [neg] at hc
      simpa [corners,sub_eq_add_neg] using And.intro hc.2 hc.1
  have finish : z=0 ∨ w=0 → S.a=0 ∨ S.b=0 := by
    rintro (Z|W)
    · left; exact_mod_cast ((div_eq_zero_iff.mp Z).resolve_right sn)
    · right; exact_mod_cast ((div_eq_zero_iff.mp W).resolve_right sn)
  apply finish
  rcases legs with a|b
  · exact (points (by linarith only [circle] : w^2+z^2=1) (normalize a pa)).symm
  · exact points circle (normalize b pb)

def offsets (a b : ℤ) : Prop :=
  ((a=20064 ∨ a= -20064) ∧ b=0) ∨ (a=0 ∧ (b=20064 ∨ b= -20064))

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

private theorem offset_of_unit {a b v : ℤ} (circ : a^2+b^2=34225^2)
    (legs : a.natAbs=20064 ∨ b.natAbs=20064) (unit : v^2=1)
    (p : Pair (34225:ℤ) (a*v)) : a*v=20064 ∨ a*v= -20064 := by
  have sq {z : ℤ} (hz : z.natAbs=20064) : z^2=20064^2 := by
    exact sq_of_natAbs hz
  rcases legs with h|h
  · exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [mul_pow,unit,mul_one,sq h])
  · have H : (a*v)^2=27727^2 := by rw [mul_pow,unit,mul_one]; linarith only [circ,sq h]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ H with z|z <;> rw [z] at p <;> exfalso <;>
      revert p <;> unfold Pair <;> decide +kernel

private theorem grid_first (points : AxisRule) (T S : Triangle) {e : ℕ} (mark : Other T)
    (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    e=185 ∧ offsets (T.a*S.a) (T.b*S.b) := by
  obtain ⟨pa,pb⟩ := Circle3721.corner_pairs _ _ _ sq
  have axis := axis_of_board_tests points T S mark E pa pb
  obtain ⟨ht,L⟩ := mark
  obtain ⟨one,H⟩ := axis_unit S axis
  have ee : e^2=185^2 := by simpa [ht,one] using E
  have he : e=185 := by simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt ee
  subst e
  have C := T.circle
  rw [ht] at C
  refine ⟨rfl,?_⟩
  rcases axis with az|bz
  · exact Or.inr ⟨by rw [az,mul_zero],offset_of_unit (by rw [add_comm]; exact C) L.symm
      (by simpa [az] using H) pb⟩
  · exact Or.inl ⟨offset_of_unit C L (by simpa [bz] using H) pa,by rw [bz,mul_zero]⟩

private theorem of_offsets {a b : ℤ} (h : offsets a b) :
    ∀ i j, PositiveSquare (grid (185^2) a b i j) := by
  rintro i j
  rcases h with ⟨h|h,rfl⟩|⟨rfl,h|h⟩ <;> rw [h] <;> fin_cases i <;> fin_cases j <;>
    first | exact ⟨by decide,119,by decide⟩ | exact ⟨by decide,185,by decide⟩ |
      exact ⟨by decide,233,by decide⟩

theorem board_fiber (points : AxisRule) (T S : Triangle) {e : ℕ} (h : Other T ∨ Other S) (E : e^2=T.h*S.h) :
    (∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) ↔
      e=185 ∧ offsets (T.a*S.a) (T.b*S.b) := by
  constructor
  · intro sq
    rcases h with ht|hs
    · exact grid_first points T S ht E sq
    · simpa only [mul_comm S.a T.a,mul_comm S.b T.b] using grid_first points S T hs
        (by simpa only [Nat.mul_comm S.h T.h] using E)
        (by simpa only [mul_comm S.a T.a,mul_comm S.b T.b] using sq)
  · rintro ⟨rfl,p⟩
    exact of_offsets p

theorem board_collision (points : AxisRule) (T S : Triangle) {e : ℕ}
    (hyp : Other T ∨ Other S) (E : e^2=T.h*S.h)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)) :
    ¬(grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b)).Injective2 := by
  obtain ⟨pa,pb⟩ := Circle3721.corner_pairs _ _ _ sq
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

end Circle34225Other
