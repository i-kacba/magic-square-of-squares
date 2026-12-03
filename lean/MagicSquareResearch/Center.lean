import FormalConjectures.Wikipedia.MagicSquares

/-! An integer normal form for the eight magic lines and for the exact upstream problem. -/

namespace MagicSquareCenter

def grid (m a b : ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![m+a, m-a-b, m+b], ![m-a+b, m, m+a-b], ![m-b, m+a+b, m-a]]

def Lines (g : Fin 3 → Fin 3 → ℤ) (s : ℤ) : Prop :=
  (∀ i, ∑ j, g i j = s) ∧ (∀ j, ∑ i, g i j = s) ∧
  g 0 0 + g 1 1 + g 2 2 = s ∧ g 0 2 + g 1 1 + g 2 0 = s

theorem lines_iff (g : Fin 3 → Fin 3 → ℤ) (s : ℤ) :
    Lines g s ↔ s = 3 * g 1 1 ∧
      g = grid (g 1 1) (g 0 0 - g 1 1) (g 0 2 - g 1 1) := by
  constructor
  · rintro ⟨r,c,h,k⟩
    have r0 := r 0
    have r1 := r 1
    have r2 := r 2
    have c0 := c 0
    have c1 := c 1
    have c2 := c 2
    simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
    constructor
    · omega
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [grid] <;> omega
  · rintro ⟨hs,hg⟩
    generalize hm : g 1 1 = m at hs hg
    generalize ha : g 0 0 - m = a at hg
    generalize hb : g 0 2 - m = b at hg
    rw [hs, hg]
    constructor
    · intro i
      fin_cases i <;> simp [grid, Fin.sum_univ_three] <;> ring
    constructor
    · intro j
      fin_cases j <;> simp [grid, Fin.sum_univ_three] <;> ring
    constructor <;> simp [grid] <;> ring

theorem grid_lines (m a b : ℤ) : Lines (grid m a b) (3*m) := by
  apply (lines_iff _ _).mpr
  simp [grid]

theorem opposite_pairs (g : Fin 3 → Fin 3 → ℤ) {s : ℤ} (h : Lines g s) :
    s = 3 * g 1 1 ∧ g 0 0 + g 2 2 = 2*g 1 1 ∧ g 0 1 + g 2 1 = 2*g 1 1 ∧
    g 0 2 + g 2 0 = 2*g 1 1 ∧ g 1 0 + g 1 2 = 2*g 1 1 := by
  obtain ⟨hs, hg⟩ := (lines_iff _ _).mp h
  refine ⟨hs, ?_⟩
  generalize hm : g 1 1 = m at hg ⊢
  generalize ha : g 0 0 - m = a at hg
  generalize hb : g 0 2 - m = b at hg
  rw [hg]
  simp [grid]; omega

/-- A positive integer value that is a square of a natural root. -/
def PositiveSquare (z : ℤ) : Prop := 0 < z ∧ ∃ n : ℕ, z = (n : ℤ)^2

def Centered : Prop :=
  ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
    (grid ((e : ℤ)^2) a b).Injective2 ∧
    ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)

theorem official_iff_centered : (type_of% @MagicSquares.exists_magic_square_squares) ↔ Centered := by
  constructor
  · rintro ⟨g,t,inj,sq,row,col,diag,anti⟩
    let G (i j : Fin 3) : ℤ := g i j
    have hl : Lines G (t : ℤ) := by
      refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
      · dsimp [G]; exact_mod_cast row i
      · dsimp [G]; exact_mod_cast col j
      · dsimp [G]; exact_mod_cast diag
      · dsimp [G]; exact_mod_cast anti
    obtain ⟨e,he⟩ := (sq 1 1).2
    have hm : G 1 1 = (e : ℤ)^2 := by dsimp [G]; rw [he]; push_cast; ring
    have hpos := (sq 1 1).1
    have hepos : 0 < e := Nat.pos_of_ne_zero (fun hz => by simpa [he, hz] using hpos)
    obtain ⟨_,hg⟩ := (lines_iff _ _).mp hl
    rw [hm] at hg
    refine ⟨e, G 0 0 - (e : ℤ)^2, G 0 2 - (e : ℤ)^2, hepos, ?_, ?_⟩
    · rw [← hg]
      intro i k j l h
      change (g i j : ℤ) = (g k l : ℤ) at h
      exact inj (by exact_mod_cast h : g i j = g k l)
    · rw [← hg]
      intro i j
      obtain ⟨hp,n,hn⟩ := sq i j
      refine ⟨by dsimp [G]; exact_mod_cast hp, n, ?_⟩
      dsimp [G]; rw [hn]; push_cast; ring
  · rintro ⟨e,a,b,_,hinj,hsq⟩
    let G := grid ((e : ℤ)^2) a b
    let g (i j : Fin 3) := (G i j).toNat
    have castg (i j : Fin 3) : (g i j : ℤ) = G i j :=
      Int.toNat_of_nonneg (hsq i j).1.le
    obtain ⟨hr,hc,hd,ha⟩ := grid_lines ((e : ℤ)^2) a b
    refine ⟨g,3*e^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i k j l eq
      apply hinj
      change G i j = G k l
      rw [← castg, ← castg, eq]
    · intro i j
      obtain ⟨hp,n,hn⟩ := hsq i j
      change 0 < G i j at hp
      change G i j = _ at hn
      rw [← castg] at hp hn
      refine ⟨by exact_mod_cast hp, n, ?_⟩
      rw [pow_two] at hn
      exact_mod_cast hn
    · intro i
      have hh := hr i
      change ∑ j, G i j = _ at hh
      simp only [← castg] at hh
      exact_mod_cast hh
    · intro j
      have hh := hc j
      change ∑ i, G i j = _ at hh
      simp only [← castg] at hh
      exact_mod_cast hh
    · change G 0 0 + G 1 1 + G 2 2 = _ at hd
      simp only [← castg] at hd
      exact_mod_cast hd
    · change G 0 2 + G 1 1 + G 2 0 = _ at ha
      simp only [← castg] at ha
      exact_mod_cast ha

#print axioms lines_iff
#print axioms grid_lines
#print axioms opposite_pairs
#print axioms official_iff_centered

end MagicSquareCenter
