import MagicSquareResearch.FourCellPatterns
import MagicSquareResearch.GridCollisions
import MagicSquareResearch.ThreePrimeDoubleInteriorFourSquares

/-! The two exact geometric classifications give forbidden ratios on the original board. -/
namespace MagicSquareCenter.FourCell

private theorem squares_of_values {m a b : ℤ} (sq : ∀ i j, PositiveSquare (grid m a b i j))
    {x : ℤ} (hx : x ∈ values a b) : PositiveSquare (m+x) := by
  simp [values] at hx
  rcases hx with h|h|h|h|h|h|h|h|h
  all_goals subst x
  · convert sq 0 1 using 1 <;> simp [grid] <;> ring
  · convert sq 2 2 using 1 <;> simp [grid] <;> ring
  · convert sq 1 0 using 1 <;> simp [grid] <;> ring
  · convert sq 2 0 using 1 <;> simp [grid] <;> ring
  · simpa [grid] using sq 1 1
  · exact sq 0 2
  · convert sq 1 2 using 1 <;> simp [grid] <;> ring
  · exact sq 0 0
  · convert sq 2 1 using 1 <;> simp [grid] <;> ring

private theorem sorted_mem (a b z : ℤ) :
    z ∈ values (max |a| |b|) (min |a| |b|) ↔ z ∈ values a b := by
  rcases le_total |a| |b| with h|h <;>
    first | rw [max_eq_right h,min_eq_left h] | rw [max_eq_left h,min_eq_right h]
  all_goals
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
      simp only [abs_of_nonneg,abs_of_nonpos,ha,hb] <;> simp [values] <;> omega

private theorem no_run {k m a b : ℤ} (hk : k=1 ∨ k=2)
    (sq : ∀ z ∈ values a b, PositiveSquare (m+z)) : ¬ Run k a b := by
  rintro ⟨x,hx,y,hy,lt,hz,hw⟩
  have s0 := sq _ hx
  have s1 := sq _ hy
  have s2 := sq _ hz
  have s3 := sq _ hw
  rcases hk with rfl|rfl
  · obtain ⟨_,u,eu⟩ := s0
    obtain ⟨_,v,ev⟩ := s1
    obtain ⟨_,w,ew⟩ := s2
    obtain ⟨_,z,ez⟩ := s3
    let d := (y-x).toNat
    have ed : (d:ℤ)=y-x := Int.toNat_of_nonneg (by omega)
    apply OMAErdos782.no_four_squares_ap (w:=u) (x:=v) (y:=w) (z:=z) (d:=d)
    · omega
    · exact_mod_cast (show (v:ℤ)^2=(u:ℤ)^2+(d:ℤ) by omega)
    · exact_mod_cast (show (w:ℤ)^2=(v:ℤ)^2+(d:ℤ) by omega)
    · exact_mod_cast (show (z:ℤ)^2=(w:ℤ)^2+(d:ℤ) by omega)
  · let mid := m+x+2*(y-x)
    have h := MagicSquareCollisions.symmetric_four (m:=mid) (d:=y-x)
      (by convert s1 using 1 <;> dsimp [mid] <;> ring)
      (by convert s2 using 1 <;> dsimp [mid] <;> ring)
      (by convert s0 using 1 <;> dsimp [mid] <;> ring)
      (by convert s3 using 1 <;> dsimp [mid] <;> ring)
    omega

/-- Among the entries, the gap patterns 1:1:1 and 1:2:1 respectively forbid
six and seven ratios of absolute corner offsets. -/
theorem square_grid_ratio_excluded {m a b : ℤ} (sq : ∀ i j, PositiveSquare (grid m a b i j))
    (ha : a≠0) (hb : b≠0) :
    ¬ Listed 2 (max |a| |b|) (min |a| |b|) := by
  let A := max |a| |b|
  let B := min |a| |b|
  have bp : 0<B := lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
  have ba : B≤A := (min_le_left ..).trans (le_max_left ..)
  apply mt ((run_iff_listed (k:=2) (Or.inr rfl) bp ba).mpr)
  apply no_run (m:=m) (Or.inr rfl)
  intro z hz
  exact squares_of_values sq ((sorted_mem a b z).mp hz)

theorem eight_lines_ratio_excluded {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j)) :
    let a := g 0 0-g 1 1
    let b := g 0 2-g 1 1
    ¬ Listed 2 (max |a| |b|) (min |a| |b|) := by
  intro a b
  let m := g 1 1
  have norm : g=grid m a b := ((lines_iff g s).mp lines).2
  have pos : ∀ i j, PositiveSquare (grid m a b i j) := by rw [←norm]; exact sq
  have inj : (grid m a b).Injective2 := by rw [←norm]; exact distinct
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff pos).mp inj
  exact square_grid_ratio_excluded pos ha hb

#print axioms square_grid_ratio_excluded
#print axioms eight_lines_ratio_excluded
end MagicSquareCenter.FourCell
