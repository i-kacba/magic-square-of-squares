import MagicSquareResearch.CollisionCurve
import MagicSquareResearch.TriangleCriterion
import MagicSquareResearch.Offsets

/-! Collisions in a positive centered grid of squares force an entire corner axis to vanish. -/
namespace MagicSquareCollisions
open MagicSquareCenter

/-- An arithmetic progression cannot have four positive square terms at offsets ±d and ±2d
unless its difference vanishes. No square assumption on the midpoint is needed. -/
theorem symmetric_four {m d : ℤ}
    (sm : PositiveSquare (m-d)) (sp : PositiveSquare (m+d))
    (tm : PositiveSquare (m-2*d)) (tp : PositiveSquare (m+2*d)) : d=0 := by
  obtain ⟨hm,a,ea⟩ := sm
  obtain ⟨hp,b,eb⟩ := sp
  obtain ⟨hn,c,ec⟩ := tm
  obtain ⟨hq,f,ef⟩ := tp
  have pm : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  let p : ℚ := (a:ℚ)*b
  let q : ℚ := (c:ℚ)*f
  have ep : p^2 = (m:ℚ)^2-(d:ℚ)^2 := by
    have e : ((a:ℤ)*b)^2=m^2-d^2 := by rw [mul_pow,←ea,←eb]; ring
    dsimp [p]; exact_mod_cast e
  have eq : q^2 = (m:ℚ)^2-4*(d:ℚ)^2 := by
    have e : ((c:ℤ)*f)^2=m^2-4*d^2 := by rw [mul_pow,←ec,←ef]; ring
    dsimp [q]; exact_mod_cast e
  have pos_root {z : ℤ} {r : ℕ} (p : 0 < z) (eq : z = (r:ℤ)^2) : 0 < r := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at eq
    omega
  have pa := pos_root hm ea
  have pb := pos_root hp eb
  have pc := pos_root hn ec
  have pf := pos_root hq ef
  have h := MagicSquareCollisionCurve.zero_ordinate
    (4*(d:ℚ)^2/(m:ℚ)^2) (4*(d:ℚ)*p*q/(m:ℚ)^3) (by
      unfold MagicSquareCollisionCurve.OnCurve
      rw [div_pow,mul_pow,mul_pow,ep,eq]
      field_simp [pm.ne']
      ring)
  by_contra hd
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast hd)) (by dsimp [p]; positivity)) (by dsimp [q]; positivity))
    (pow_ne_zero _ pm.ne')) h

private theorem grid_distinct {m a b : ℤ} (ha : a≠0) (hb : b≠0) (hs : a≠b) (ht : a≠-b)
    (hu : a≠2*b) (hv : a≠ -(2*b)) (hw : b≠2*a) (hz : b≠ -(2*a)) :
    (grid m a b).Injective2 := by
  intro i k j l eq
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [grid] at eq ⊢ <;> omega

theorem distinct_iff {m a b : ℤ} (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    (grid m a b).Injective2 ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro inj
    constructor
    · rintro rfl
      have q := inj (show grid m 0 b 0 0 = grid m 0 b 1 1 by simp [grid])
      norm_num at q
    · rintro rfl
      have q := inj (show grid m a 0 0 2 = grid m a 0 1 1 by simp [grid])
      norm_num at q
  · rintro ⟨ha,hb⟩
    let P (t : ℤ) := PositiveSquare (m-t) ∧ PositiveSquare (m+t)
    have neg {t : ℤ} (h : P t) : P (-t) := by simpa [P,sub_neg_eq_add,←sub_eq_add_neg] using And.intro h.2 h.1
    have no {t : ℤ} (nz : t ≠ 0) (h : P t) (k : P (2*t)) : False :=
      nz (symmetric_four h.1 h.2 k.1 k.2)
    have pa : P a := ⟨by simpa [grid] using sq 2 2,by simpa [grid] using sq 0 0⟩
    have pb : P b := ⟨by simpa [grid] using sq 2 0,by simpa [grid] using sq 0 2⟩
    have ps : P (a+b) := ⟨by simpa [grid,sub_add_eq_sub_sub] using sq 0 1,
      by simpa [grid,add_assoc] using sq 2 1⟩
    have pt : P (a-b) := ⟨by convert sq 1 0 using 1; simp [grid]; ring,
      by convert sq 1 2 using 1; simp [grid]; ring⟩
    apply grid_distinct ha hb
    · intro h; exact no ha pa ((show a+b=2*a by omega) ▸ ps)
    · intro h; exact no ha pa ((show a-b=2*a by omega) ▸ pt)
    · intro h; exact no hb pb (h ▸ pa)
    · intro h; exact no hb pb ((show -a=2*b by omega) ▸ neg pa)
    · intro h; exact no ha pa (h ▸ pb)
    · intro h; exact no ha pa ((show -b=2*a by omega) ▸ neg pb)

theorem official_iff_nonzero_offsets :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (a b : ℤ), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
        ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by
  rw [official_iff_centered]
  constructor
  · rintro ⟨e,a,b,he,hinj,sq⟩
    obtain ⟨ha,hb⟩ := (distinct_iff sq).mp hinj
    exact ⟨e,a,b,he,ha,hb,sq⟩
  · rintro ⟨e,a,b,he,ha,hb,sq⟩
    exact ⟨e,a,b,he,(distinct_iff sq).mpr ⟨ha,hb⟩,sq⟩

theorem offset_double_excluded {e : ℕ} {d : ℤ} (h : Offset e d) : ¬Offset e (2*d) := by
  intro k
  exact h.1.ne' (symmetric_four h.2.1 h.2.2 k.2.1 k.2.2)

theorem grid_positive_iff (m a b : ℤ) :
    (∀ i j, 0 < grid m a b i j) ↔ |a|+|b| < m := by
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 1 0
    have h3 := h 1 2
    have h4 := h 2 1
    simp [grid] at h1 h2 h3 h4
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      (first | rw [abs_of_nonneg ha] | rw [abs_of_nonpos ha]) <;>
      (first | rw [abs_of_nonneg hb] | rw [abs_of_nonpos hb]) <;> omega
  · intro h i j
    have al := neg_abs_le a
    have au := le_abs_self a
    have bl := neg_abs_le b
    have bu := le_abs_self b
    have ap := abs_nonneg a
    have bp := abs_nonneg b
    fin_cases i <;> fin_cases j <;> simp [grid] <;> omega

open MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareTriangleCriterion

theorem official_iff_four_corner_tests :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (T S : Triangle),
        let m := (e:ℤ)^2
        let a := T.a*S.a
        let b := T.b*S.b
        0 < e ∧ e^2=T.h*S.h ∧ a ≠ 0 ∧ b ≠ 0 ∧ |a|+|b| < m ∧ Pair m a ∧ Pair m b := by
  constructor
  · intro h
    obtain ⟨e,T,S,he,eq,_,_,inj,pos,ac,bd⟩ := official_iff_filtered_triangles.mp h
    have sq := squares_of_corner_pairs T S he eq pos ac bd
    obtain ⟨ha,hb⟩ := (distinct_iff sq).mp inj
    exact ⟨e,T,S,he,eq,ha,hb,(grid_positive_iff ..).mp pos,ac,bd⟩
  · rintro ⟨e,T,S,he,eq,ha,hb,small,ac,bd⟩
    have sq := squares_of_corner_pairs T S he eq ((grid_positive_iff ..).mpr small) ac bd
    exact official_iff_nonzero_offsets.mpr ⟨e,T.a*S.a,T.b*S.b,he,ha,hb,sq⟩

#print axioms official_iff_four_corner_tests
#print axioms offset_double_excluded
#print axioms symmetric_four
#print axioms distinct_iff
#print axioms official_iff_nonzero_offsets
end MagicSquareCollisions
