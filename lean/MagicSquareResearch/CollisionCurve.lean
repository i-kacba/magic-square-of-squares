import MagicSquareResearch.Secant35Dyadic

/-! An explicit descent on the elliptic quotient of five squares in arithmetic progression. -/
namespace MagicSquareCollisionCurve
open MagicSquareDescent195

abbrev OnCurve (x y : ℚ) : Prop := y^2 = x*(x-1)*(x-4)
def Split (x : ℚ) : Prop := 4 < x ∧ IsSquare x ∧ IsSquare (x-1) ∧ IsSquare (x-4)
def Dup (x : ℚ) := (x^2-4)^2 / (4*x*(x-1)*(x-4))

private theorem original_square {x y : ℚ} (hx : x ≠ 0) (hy : OnCurve x y) : IsSquare x := by
  obtain ⟨d,hs,hd,hq,t,ht⟩ :=
    quartic_of_point (a := -5) (b := 4) hx (y:=y) (by norm_num; linear_combination hy)
  have dp : 0 < d := by
    by_contra! h
    have nonpos : x ≤ 0 := ht ▸ mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (sq_nonneg _)
    have neg := lt_of_le_of_ne nonpos hx
    have bad : x*(x-1)*(x-4) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith)) (by linarith)
    nlinarith only [hy,sq_nonneg y,bad]
  have dvd2 : d ∣ 2 := (hs.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp (by norm_num; exact hd)
  have bound := Int.le_of_dvd (by decide : (0:ℤ) < 2) dvd2
  interval_cases d
  · exact (isSquare_iff_exists_sq x).mpr ⟨t,by simpa using ht⟩
  · obtain ⟨r,s,n,cp,eq⟩ := hq
    have eq3 := congrArg (fun z : ℤ => (z:ZMod 3)) eq
    norm_num at eq3
    have check : ∀ a b c : ZMod 3, c^2 = 2*a^4+(-5)*a^2*b^2+2*b^4 → a=0 ∧ b=0 := by decide +kernel
    obtain ⟨hr,hs'⟩ := check r s n (by convert eq3 using 1; ring)
    have g := Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr))
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hs'))
    rw [(Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one] at g
    norm_num at g

private theorem divisors_three {d : ℤ} (h : d ∣ -3) :
    d=1 ∨ d= -1 ∨ d=3 ∨ d= -3 := by
  have b : d.natAbs ≤ 3 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr h)
  have lo : -3 ≤ d := by omega
  have hi : d ≤ 3 := by omega
  interval_cases d <;> norm_num at *

private theorem split_of_roots {x p q r : ℚ} (hp : x = p ^ 2)
    (hq : x - 1 = q ^ 2) (hr : x - 4 = r ^ 2) (hr0 : r ≠ 0) : Split x := by
  refine ⟨?_, (isSquare_iff_exists_sq _).mpr ⟨p, hp⟩,
    (isSquare_iff_exists_sq _).mpr ⟨q, hq⟩, (isSquare_iff_exists_sq _).mpr ⟨r, hr⟩⟩
  nlinarith only [hr, sq_pos_of_ne_zero hr0]

private theorem dup_congr {u x : ℚ} (hu : Split u)
    (hx : x * (x - 1) * (x - 4) ≠ 0)
    (h : (u ^ 2 - 4) ^ 2 * (4 * x * (x - 1) * (x - 4)) =
      (x ^ 2 - 4) ^ 2 * (4 * u * (u - 1) * (u - 4))) : Dup u = Dup x := by
  have up := hu.1
  have dx : (4 : ℚ) * x * (x - 1) * (x - 4) ≠ 0 := by
    rw [show (4 : ℚ) * x * (x - 1) * (x - 4) = 4 * (x * (x - 1) * (x - 4)) by ring]
    exact mul_ne_zero (by norm_num) hx
  have du : (4 : ℚ) * u * (u - 1) * (u - 4) ≠ 0 := by
    have hu0 : 0 < u := by linarith
    have hu1 : 0 < u - 1 := by linarith
    have hu4 : 0 < u - 4 := by linarith
    positivity
  exact (div_eq_div_iff du dx).mpr h

theorem split_representative {x y : ℚ} (hy0 : y ≠ 0) (hy : OnCurve x y) :
    ∃ u : ℚ, Split u ∧ Dup u = Dup x := by
  have hf : x * (x - 1) * (x - 4) ≠ 0 := hy ▸ pow_ne_zero _ hy0
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).1
  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).2
  have h4 := (mul_ne_zero_iff.mp hf).2
  obtain ⟨p, hp⟩ := (original_square hx hy).exists_sq
  have hp0 : p ≠ 0 := fun eq => hx (by simp [hp, eq])
  obtain ⟨d, _, hd, _, r, hr⟩ :=
    quartic_of_point (a := -2) (b := -3) (x := x-1) (y := y) h1
      (by norm_num; linear_combination hy)
  have dn : (d:ℚ) ≠ 0 := fun h => h1 (by simp [hr,h])
  have rn : r ≠ 0 := fun h => h1 (by simp [hr,h])
  let s := y / (p * d * r)
  have yz : y^2 = p^2*((d:ℚ)*r^2)*(x-4) := by rw [←hp,←hr]; exact hy
  have hs : x - 4 = (d:ℚ) * s^2 := by
    dsimp [s]
    field_simp
    rw [yz]
    ring
  have hs0 : s ≠ 0 := fun eq => h4 (by simp [hs, eq])
  rcases divisors_three hd with hd | hd | hd | hd
  · norm_num [hd] at hr hs
    exact ⟨x, split_of_roots hp hr hs hs0, rfl⟩
  · norm_num [hd] at hr hs
    have hu : Split (4 / x) := by
      refine split_of_roots (p := 2 / p) (q := s / p) (r := 2 * r / p) ?_ ?_ ?_ (by positivity)
      · rw [hp]; field_simp; ring
      · rw [show 4 / x - 1 = -(x - 4) / x by field_simp; ring, hs, hp]
        field_simp

      · rw [show 4 / x - 4 = -4 * (x - 1) / x by field_simp; ring, hr, hp]
        field_simp
        ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split (4 * (x - 1) / (x - 4)) := by
      refine split_of_roots (p := 2 * r / s) (q := p / s) (r := 2 / s)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp; ring
      · rw [show 4 * (x - 1) / (x - 4) - 1 = 3 * x / (x - 4) by field_simp; ring]
        rw [hs, hp]; field_simp
      · rw [show 4 * (x - 1) / (x - 4) - 4 = 12 / (x - 4) by field_simp; ring]
        rw [hs]; field_simp; ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split ((x - 4) / (x - 1)) := by
      refine split_of_roots (p := s / r) (q := 1 / r) (r := p / r)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp
      · rw [show (x - 4) / (x - 1) - 1 = -3 / (x - 1) by field_simp; ring]
        rw [hr]; field_simp
      · rw [show (x - 4) / (x - 1) - 4 = -3 * x / (x - 1) by field_simp; ring]
        rw [hr, hp]; field_simp
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring

private theorem pos_root {z : ℚ} (hz : 0 < z) (sq : IsSquare z) :
    ∃ r : ℚ, 0 < r ∧ z = r^2 := by
  obtain ⟨t,ht⟩ := sq.exists_sq
  exact ⟨|t|,abs_pos.mpr (fun h => by simp [h] at ht; linarith),by simpa using ht⟩

private theorem split_halves {x : ℚ} (hx : Split x) : ∃ u : ℚ, Split u ∧ Dup u = x := by
  obtain ⟨big,sp,sq,sr⟩ := hx
  obtain ⟨p,pp,hp⟩ := pos_root (by linarith : 0 < x) sp
  obtain ⟨q,pq,hq⟩ := pos_root (by linarith : 0 < x-1) sq
  obtain ⟨r,pr,hr⟩ := pos_root (by linarith : 0 < x-4) sr
  let h := (p+q)*(p+r)
  let y := (p+q)*(p+r)*(q+r)
  have e1 : h-1 = (q+p)*(q+r) := by dsimp [h]; linear_combination hq-hp
  have e4 : h-4 = (r+p)*(r+q) := by dsimp [h]; linear_combination hr-hp
  have c : OnCurve h y := by unfold OnCurve; rw [e1,e4]; dsimp [h,y]; ring
  have dy : h^2-4 = 2*p*y := by
    have one : p^2-q^2=1 := by linarith only [hp,hq]
    have four : p^2-r^2=4 := by linarith only [hp,hr]
    calc
      h^2-4 = h^2-(p^2-q^2)*(p^2-r^2) := by rw [one,four]; ring
      _ = 2*p*y := by dsimp [h,y]; ring
  obtain ⟨u,hu,eq⟩ := split_representative (by dsimp [y]; positivity) c
  refine ⟨u,hu,eq.trans ?_⟩
  rw [Dup,dy,show 4*h*(h-1)*(h-4) = 4*y^2 by rw [c]; ring,hp]
  have yn : y ≠ 0 := by dsimp [y]; positivity
  field_simp
  ring

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private theorem v_four : v₂ 4 = 2 := by decide +kernel
private theorem v_1 : v₂ 1 = 0 := by decide +kernel

private theorem dup_valuation {x : ℚ} (h : Split x) :
    (-v₂ x).toNat < (-v₂ (Dup x)).toNat := by
  obtain ⟨hx, hsq, hs1, hs4⟩ := h
  have hx0 : x ≠ 0 := by linarith
  have h1 : x - 1 ≠ 0 := by linarith
  have h4 : x - 4 ≠ 0 := by linarith
  have hn : x ^ 2 - 4 ≠ 0 := by
    rw [show x ^ 2 - 4 = (x - 2) * (x + 2) by ring]
    exact mul_ne_zero (by linarith) (by linarith)
  have hden : 4 * x * (x - 1) * (x - 4) ≠ 0 := by positivity
  have form : v₂ (Dup x) =
      2 * v₂ (x ^ 2 - 4) - (2 + v₂ x + v₂ (x - 1) + v₂ (x - 4)) := by
    rw [Dup, padicValRat.div (pow_ne_zero _ hn) hden, padicValRat.pow,
      padicValRat.mul (by positivity) h4, padicValRat.mul (by positivity) h1,
      padicValRat.mul (by norm_num) hx0, v_four]
    norm_num
  by_cases hv : v₂ x < 0
  · have e1 := MagicSquareSecant35.v_sub_lt h1 hx0 (by norm_num : (1 : ℚ) ≠ 0) (by rwa [v_1])
    have e4 := MagicSquareSecant35.v_sub_lt h4 hx0 (by norm_num : (4 : ℚ) ≠ 0) (by rw [v_four]; omega)
    have en := MagicSquareSecant35.v_sub_lt hn (pow_ne_zero _ hx0) (by norm_num : (4 : ℚ) ≠ 0)
      (by rw [padicValRat.pow, v_four]; norm_num; omega)
    rw [e1, e4, en, padicValRat.pow] at form
    norm_num at form
    omega
  · have vu := MagicSquareSecant35.integral_square_unit 1 (by decide +kernel) hsq hs1 (le_of_not_gt hv)
    have e4 := MagicSquareSecant35.v_sub_lt h4 hx0 (by norm_num : (4 : ℚ) ≠ 0) (by rw [v_four, vu]; decide)
    have en := MagicSquareSecant35.v_sub_lt hn (pow_ne_zero _ hx0) (by norm_num : (4 : ℚ) ≠ 0)
      (by rw [padicValRat.pow, v_four, vu]; norm_num)
    have low := padicValRat.min_le_padicValRat_add (p := 2)
      (show x + -1 ≠ 0 by simpa only [← sub_eq_add_neg] using h1)
    rw [padicValRat.neg, v_1, vu, min_self, ← sub_eq_add_neg] at low
    rw [e4, en, padicValRat.pow, vu] at form
    norm_num at form
    omega

theorem no_split (x : ℚ) : ¬Split x := by
  intro hx
  let P (n : ℕ) := ∃ x : ℚ, Split x ∧ (-padicValRat 2 x).toNat = n
  have hP : ∃ n, P n := ⟨_, x, hx, rfl⟩
  classical
  obtain ⟨a, ha, e⟩ := Nat.find_spec hP
  obtain ⟨u, hu, eq⟩ := split_halves ha
  have lt := dup_valuation hu
  rw [eq, e] at lt
  exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨u, hu, rfl⟩)) lt

theorem zero_ordinate : ∀ x y : ℚ, OnCurve x y → y = 0 := by
  intro x y heq
  by_contra hy
  obtain ⟨u, hu, _⟩ := split_representative hy heq
  exact no_split u hu

#print axioms zero_ordinate
end MagicSquareCollisionCurve
