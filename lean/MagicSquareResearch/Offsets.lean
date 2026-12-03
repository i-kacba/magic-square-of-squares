import MagicSquareResearch.Center

/-! Four positive opposite-square offsets give an exact witness test. -/

namespace MagicSquareCenter

def Offset (e : ℕ) (d : ℤ) : Prop :=
  0 < d ∧ PositiveSquare ((e : ℤ)^2 - d) ∧ PositiveSquare ((e : ℤ)^2 + d)

def directions (a b : ℤ) : Fin 4 → ℤ := ![a, b, a+b, a-b]

private abbrev Slot := Option (Fin 4 × Bool)

private def location : Slot → Fin 3 × Fin 3
  | none => (1,1)
  | some (i,true) => ![(0,0), (0,2), (2,1), (1,2)] i
  | some (i,false) => ![(2,2), (2,0), (0,1), (1,0)] i

private theorem location_bij : Function.Bijective location := by decide

private def displacement (v : Fin 4 → ℤ) : Slot → ℤ
  | none => 0
  | some (i,true) => v i
  | some (i,false) => -(v i)

private theorem read_slot (m a b : ℤ) (x : Slot) :
    grid m a b (location x).1 (location x).2 = m + displacement (directions a b) x := by
  rcases x with _ | ⟨i,s⟩
  · simp [location, grid, displacement]
  · cases s <;> fin_cases i <;> simp [location, grid, directions, displacement] <;> ring

private theorem abs_displacement (v : Fin 4 → ℤ) (i : Fin 4) (s : Bool) :
    |displacement v (some (i,s))| = |v i| := by cases s <;> simp [displacement]

private theorem distinct_iff (v : Fin 4 → ℤ) :
    Function.Injective (displacement v) ↔
      (∀ i, v i ≠ 0) ∧ Function.Injective (fun i => |v i|) := by
  constructor
  · intro inj
    constructor
    · intro i hz
      have hh := inj (show displacement v (some (i,true)) = displacement v none by simpa [displacement] using hz)
      cases hh
    · intro i j eq
      change |v i| = |v j| at eq
      rcases abs_eq_abs.mp eq with h | h
      · have hh := inj (show displacement v (some (i,true)) = displacement v (some (j,true)) from h)
        simpa using hh
      · have hh := inj (show displacement v (some (i,true)) = displacement v (some (j,false)) from h)
        simp at hh
  · rintro ⟨nz,uniq⟩ x y eq
    rcases x with _ | ⟨i,s⟩ <;> rcases y with _ | ⟨j,t⟩
    · rfl
    · have h0 := nz j
      cases t <;> simp [displacement] at eq <;> omega
    · cases s <;> simp_all [displacement]
    · have h := congrArg abs eq
      simp only [abs_displacement] at h
      obtain rfl := uniq h
      cases s <;> cases t <;> simp_all [displacement] <;> grind

private theorem grid_distinct_iff (m a b : ℤ) :
    (grid m a b).Injective2 ↔ Function.Injective (displacement (directions a b)) := by
  constructor
  · intro hinj x y h
    apply location_bij.1
    apply Prod.ext
    all_goals
      have eq : grid m a b (location x).1 (location x).2 = grid m a b (location y).1 (location y).2 := by rw [read_slot,read_slot,h]
    · exact (hinj eq).1
    · exact (hinj eq).2
  · intro hinj i k j l eq
    obtain ⟨x,hx⟩ := location_bij.2 (i,j)
    obtain ⟨y,hy⟩ := location_bij.2 (k,l)
    have h : m + displacement (directions a b) x = m + displacement (directions a b) y := by
      rw [← read_slot, ← read_slot, hx, hy]; exact eq
    obtain rfl := hinj (add_left_cancel h)
    simpa using hx.symm.trans hy

theorem official_iff_offsets :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
        Function.Injective (fun i => |directions a b i|) ∧
        ∀ i, Offset e |directions a b i| := by
  rw [official_iff_centered]
  constructor
  · rintro ⟨e,a,b,he,hinj,hsq⟩
    obtain ⟨nz,uniq⟩ := (distinct_iff _).mp ((grid_distinct_iff _ _ _).mp hinj)
    refine ⟨e,a,b,he,uniq,fun i => ⟨abs_pos.mpr (nz i), ?_⟩⟩
    have H (s : Bool) := hsq (location (some (i,s))).1 (location (some (i,s))).2
    simp only [read_slot] at H
    have hp := H true
    have hn := H false
    simp only [displacement, ← sub_eq_add_neg] at hp hn
    rcases le_total 0 (directions a b i) with h | h
    · simpa [abs_of_nonneg h] using And.intro hn hp
    · simpa [abs_of_nonpos h, sub_eq_add_neg] using And.intro hp hn
  · rintro ⟨e,a,b,he,uniq,off⟩
    refine ⟨e,a,b,he,(grid_distinct_iff _ _ _).mpr ((distinct_iff _).mpr ⟨fun i => abs_pos.mp (off i).1,uniq⟩), ?_⟩
    intro i j
    obtain ⟨x,hx⟩ := location_bij.2 (i,j)
    change PositiveSquare (grid _ a b (i,j).1 (i,j).2)
    rw [← hx,read_slot]
    rcases x with _ | ⟨k,s⟩
    · change PositiveSquare ((e : ℤ)^2 + 0)
      rw [add_zero]
      exact ⟨by positivity, e, rfl⟩
    · obtain ⟨_,hn,hp⟩ := off k
      rcases le_total 0 (directions a b k) with h | h
      · rw [abs_of_nonneg h] at hn hp
        cases s <;> simp [displacement, ← sub_eq_add_neg, hn, hp]
      · rw [abs_of_nonpos h] at hn hp
        cases s <;> simp_all [displacement, sub_eq_add_neg]

#print axioms official_iff_offsets

end MagicSquareCenter
