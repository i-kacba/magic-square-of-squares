import MagicSquareResearch.WitnessRectangle
import Mathlib.Data.Rat.Sqrt

namespace MagicSquares.Witness.SmoothEdge

def forms (v : ℚ) : Fin 6 → ℚ :=
  ![25+v, 25-v, 2*(26+v), 2*(26-v), 2*(74+v), 2*(74-v)]

def SixSquares (v : ℚ) : Prop := ∀ i, IsSquare (forms v i)

def Paired (v a b c : ℚ) : Prop :=
  a^2 = 625-v^2 ∧ b^2 = 676-v^2 ∧ c^2 = 5476-v^2

private theorem pos_root {z : ℚ} (hz : 0 < z) (hs : IsSquare z) :
    ∃ r : ℚ, 0 < r ∧ r^2 = z := by
  obtain ⟨r, hr⟩ := hs
  have hn : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; linarith
  refine ⟨|r|, abs_pos.mpr hn, ?_⟩
  rw [sq_abs, pow_two, ← hr]

theorem paired_of_six {v : ℚ} (hl : -25 < v) (hu : v < 25) (h : SixSquares v) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Paired v a b c := by
  obtain ⟨r₀, p₀, h₀⟩ := pos_root (show 0 < forms v 0 by simp [forms]; linarith) (h 0)
  obtain ⟨r₁, p₁, h₁⟩ := pos_root (show 0 < forms v 1 by simp [forms]; linarith) (h 1)
  obtain ⟨r₂, p₂, h₂⟩ := pos_root (show 0 < forms v 2 by simp [forms]; linarith) (h 2)
  obtain ⟨r₃, p₃, h₃⟩ := pos_root (show 0 < forms v 3 by simp [forms]; linarith) (h 3)
  obtain ⟨r₄, p₄, h₄⟩ := pos_root (show 0 < forms v 4 by simp [forms]; linarith) (h 4)
  obtain ⟨r₅, p₅, h₅⟩ := pos_root (show 0 < forms v 5 by simp [forms]; linarith) (h 5)
  refine ⟨r₀*r₁, r₂*r₃/2, r₄*r₅/2, by positivity, by positivity, by positivity, ?_⟩
  simp [forms] at h₀ h₁ h₂ h₃ h₄ h₅
  unfold Paired
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, h₀, h₁]; ring
  · rw [div_pow, mul_pow, h₂, h₃]; ring
  · rw [div_pow, mul_pow, h₄, h₅]; ring

private theorem pair_square_iff {p q w : ℚ} (hp : 0 < p) (hq : 0 < q) (hw : 0 ≤ w)
    (h : w^2 = p*q) :
    IsSquare p ∧ IsSquare q ↔ IsSquare (p+q+2*w) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hh : (w-a*b)*(w+a*b) = 0 := by rw [ha, hb] at h; linear_combination h
    rcases mul_eq_zero.mp hh with he | he
    · exact ⟨a+b, by linear_combination ha+hb+2*he⟩
    · exact ⟨a-b, by linear_combination ha+hb+2*he⟩
  · rintro ⟨r, hr⟩
    have hrn : r ≠ 0 := by intro hz; rw [hz, mul_zero] at hr; linarith
    refine ⟨⟨(p+w)/r, ?_⟩, ⟨(q+w)/r, ?_⟩⟩
    · field_simp; linear_combination -p*hr-h
    · field_simp; linear_combination -q*hr-h

private theorem square_four_mul (r : ℚ) : IsSquare (4*r) ↔ IsSquare r := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s/2, by linear_combination hs/4⟩
  · rintro ⟨s, hs⟩
    exact ⟨2*s, by linear_combination 4*hs⟩

theorem six_iff_paired_tests {v a b c : ℚ} (hl : -25 < v) (hu : v < 25)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : Paired v a b c) :
    SixSquares v ↔ IsSquare (50+2*a) ∧ IsSquare (26+b) ∧ IsSquare (74+c) := by
  obtain ⟨e₀, e₁, e₂⟩ := h
  have h₀ := pair_square_iff (show 0 < 25+v by linarith) (show 0 < 25-v by linarith) ha
    (show a^2 = (25+v)*(25-v) by linear_combination e₀)
  have h₁ := pair_square_iff (show 0 < 2*(26+v) by linarith) (show 0 < 2*(26-v) by linarith)
    (show 0 ≤ 2*b by positivity) (show (2*b)^2 = (2*(26+v))*(2*(26-v)) by linear_combination 4*e₁)
  have h₂ := pair_square_iff (show 0 < 2*(74+v) by linarith) (show 0 < 2*(74-v) by linarith)
    (show 0 ≤ 2*c by positivity) (show (2*c)^2 = (2*(74+v))*(2*(74-v)) by linear_combination 4*e₂)
  rw [show (25+v)+(25-v)+2*a = 50+2*a by ring] at h₀
  rw [show 2*(26+v)+2*(26-v)+2*(2*b) = 4*(26+b) by ring, square_four_mul] at h₁
  rw [show 2*(74+v)+2*(74-v)+2*(2*c) = 4*(74+c) by ring, square_four_mul] at h₂
  constructor
  · intro hs
    exact ⟨h₀.mp ⟨hs 0, hs 1⟩, h₁.mp ⟨hs 2, hs 3⟩, h₂.mp ⟨hs 4, hs 5⟩⟩
  · rintro ⟨s₀, s₁, s₂⟩ i
    obtain ⟨h₀a, h₀b⟩ := h₀.mpr s₀
    obtain ⟨h₁a, h₁b⟩ := h₁.mpr s₁
    obtain ⟨h₂a, h₂b⟩ := h₂.mpr s₂
    fin_cases i
    · exact h₀a
    · exact h₀b
    · exact h₁a
    · exact h₁b
    · exact h₂a
    · exact h₂b

def quartic (t : ℚ) : ℚ := (5049-t)*(t+2499)*(t+99)*(t-49)

theorem quartic_identity (t : ℚ) :
    quartic t = 2500*(t*(t+51)*(t+4851))-(t^2-247401)^2 := by unfold quartic; ring

theorem canonical_half {v a b c : ℚ} (h : Paired v a b c) :
    let t := (a+b)*(a+c)
    let y := (a+b)*(a+c)*(b+c)
    y^2 = t*(t+51)*(t+4851) ∧
    t^2-247401 = 2*y*a ∧ quartic t = (2*y*v)^2 := by
  dsimp only
  let t := (a+b)*(a+c)
  let y := (a+b)*(a+c)*(b+c)
  change y^2 = t*(t+51)*(t+4851) ∧ t^2-247401 = 2*y*a ∧ quartic t = (2*y*v)^2
  obtain ⟨ha, hb, hc⟩ := h
  have he : b^2-a^2 = 51 := by linear_combination hb-ha
  have hf : c^2-a^2 = 4851 := by linear_combination hc-ha
  have e₁ : t+51=(a+b)*(b+c) := by dsimp [t]; linear_combination -he
  have e₂ : t+4851=(a+c)*(b+c) := by dsimp [t]; linear_combination -hf
  have hy : y^2 = t*(t+51)*(t+4851) := by rw [e₁, e₂]; dsimp [t, y]; ring
  have hs : t^2-247401 = 2*y*a := by
    have hprod : t^2-2*y*a = (b^2-a^2)*(c^2-a^2) := by dsimp [t, y]; ring
    rw [he, hf] at hprod
    linarith
  exact ⟨hy, hs, by rw [quartic_identity, ← hy, hs]; linear_combination -(2*y)^2*ha⟩

theorem nonzero_lift_to_split_cover {v : ℚ} (hl : -25 < v) (hu : v < 25)
    (hv : v ≠ 0) (h : SixSquares v) :
    ∃ t y : ℚ, 49 < t ∧ t < 5049 ∧ y^2 = t*(t+51)*(t+4851) ∧ quartic t = (2*y*v)^2 := by
  obtain ⟨a, b, c, ha, hb, hc, hp⟩ := paired_of_six hl hu h
  let t := (a+b)*(a+c)
  let y := (a+b)*(a+c)*(b+c)
  have ht : 0 < t := by dsimp [t]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  obtain ⟨e₁, _, e₂⟩ := canonical_half hp
  change y^2 = t*(t+51)*(t+4851) at e₁
  change quartic t = (2*y*v)^2 at e₂
  have hpos : 0 < quartic t := by rw [e₂]; exact sq_pos_of_ne_zero (by positivity)
  have hm : 0 < (t+2499)*(t+99) := by positivity
  have hend : 0 < (5049-t)*(t-49) := by
    apply pos_of_mul_pos_right _ hm.le
    calc
      _ = quartic t := by unfold quartic; ring
      _ > 0 := hpos
  rcases mul_pos_iff.mp hend with ⟨u, l⟩ | ⟨u, l⟩ <;>
    exact ⟨t, y, by linarith, by linarith, e₁, e₂⟩

def recovered (t y : ℚ) : ℚ × ℚ × ℚ :=
  (|(t^2-247401)/(2*y)|, |((t+51)^2+244800)/(2*y)|, |((t+4851)^2-23284800)/(2*y)|)

theorem reconstructed_pairs {t y v : ℚ} (hy : y ≠ 0) (h : y^2 = t*(t+51)*(t+4851))
    (hv : quartic t = (2*y*v)^2) :
    Paired v (recovered t y).1 (recovered t y).2.1 (recovered t y).2.2 := by
  rw [quartic_identity, ← h] at hv
  dsimp only [recovered, Paired]
  refine ⟨?_, ?_, ?_⟩ <;> rw [sq_abs, div_pow]
  all_goals apply (div_eq_iff (by positivity : (2*y)^2 ≠ 0)).mpr
  · linear_combination -hv
  · linear_combination -hv-204*h
  · linear_combination -hv-19404*h

theorem cover_lift_tests {t y v : ℚ} (hl : -25<v) (hu : v<25) (hy : y ≠ 0)
    (h : y^2=t*(t+51)*(t+4851)) (hv : quartic t=(2*y*v)^2) :
    let r := recovered t y
    SixSquares v ↔ IsSquare (50+2*r.1) ∧ IsSquare (26+r.2.1) ∧ IsSquare (74+r.2.2) := by
  exact six_iff_paired_tests hl hu (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (reconstructed_pairs hy h hv)

private def add (p q : ℚ × ℚ) : ℚ × ℚ :=
  let s := if p.1=q.1 then (3*p.1^2+9804*p.1+247401)/(2*p.2)
    else (q.2-p.2)/(q.1-p.1)
  let x := s^2-4902-p.1-q.1
  (x, -p.2-s*(x-p.1))

private def half : ℚ × ℚ := (1309, 104720)
private def base : ℚ × ℚ := add half half
private def orbit : ℕ → ℚ × ℚ
  | 0 => base
  | n+1 => add (orbit n) base

private def board (v : ℚ) := Rectangle.grid ((24+v)/50) ((24-v)/50) 1

theorem seed_and_orbit_certificate :
    base = (49,4900) ∧ orbit 1 = (625,-48100) ∧
    SixSquares 24 ∧ SixSquares (-24) ∧ ¬ IsSquare (forms 0 2) ∧
    board 24 0 2 = board 24 1 1 ∧ board (-24) 0 0 = board (-24) 1 1 ∧
    (∀ i : Fin 8, let p := orbit i.val; p.2^2 = p.1*(p.1+51)*(p.1+4851)) ∧
    (∀ i : Fin 8, let p := orbit i.val; IsSquare p.1 ∧ IsSquare (p.1+51) ∧ IsSquare (p.1+4851)) ∧
    ∀ i : Fin 6, ¬ IsSquare (625-(orbit (i.val+2)).1) := by
  unfold SixSquares
  decide +kernel

theorem no_completion_in_orbit (i : Fin 8) {v : ℚ} (hv : v^2 = 625-(orbit i.val).1)
    (h : SixSquares v) : v=24 ∨ v = -24 := by
  obtain ⟨hb, hp, _, _, hzero, _, _, _, _, hn⟩ := seed_and_orbit_certificate
  by_cases hfirst : i.val=0
  · rw [hfirst] at hv
    change v^2 = 625-base.1 at hv
    rw [hb] at hv
    norm_num at hv
    have hh : (v-24)*(v+24)=0 := by linear_combination hv
    rcases mul_eq_zero.mp hh with he | he
    · left; linarith
    · right; linarith
  by_cases hsecond : i.val=1
  · rw [hsecond, hp] at hv
    norm_num at hv
    subst v
    exact False.elim (hzero (h 2))
  let j : Fin 6 := ⟨i.val-2, by omega⟩
  have hj : j.val+2=i.val := by dsimp [j]; omega
  exact False.elim (hn j ⟨v, by rw [hj]; simpa [pow_two] using hv.symm⟩)

#print axioms paired_of_six
#print axioms six_iff_paired_tests
#print axioms canonical_half
#print axioms nonzero_lift_to_split_cover
#print axioms reconstructed_pairs
#print axioms cover_lift_tests
#print axioms seed_and_orbit_certificate
#print axioms no_completion_in_orbit

end MagicSquares.Witness.SmoothEdge
