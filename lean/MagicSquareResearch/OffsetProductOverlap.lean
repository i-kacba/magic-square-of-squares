import MagicSquareResearch.MixedPhaseDenominatorGCD
import MagicSquareResearch.WitnessDescent

/-! The denominator overlap computed from the four integral directions. -/

namespace MagicSquareCenter.OffsetProductOverlap

open PhaseRelations

def offsetProduct (a b : ℤ) : ℤ := a * b * (a + b) * (a - b)

def offsetContent (e : ℕ) (a b : ℤ) : ℕ := (e^2).gcd (offsetProduct a b).natAbs

theorem direction_contents_pairwise {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    Pairwise fun i j : Fin 4 =>
      ((e^2).gcd (directions a b i).natAbs).Coprime ((e^2).gcd (directions a b j).natAbs) := by
  intro i j ne
  apply Nat.coprime_of_dvd'
  intro p hp pi pj
  have pe := hp.dvd_of_dvd_pow (pi.trans (Nat.gcd_dvd_left _ _))
  have odd : p ≠ 2 := by
    rintro rfl
    have := Nat.odd_iff.mp (primitive_center_odd prim sq)
    omega
  exact (MagicSquares.Witness.no_two_directions hp odd ne
    (primitive_center_prime_not_dvd_both_offsets prim hp pe)
    ⟨Int.natCast_dvd.mpr (pi.trans (Nat.gcd_dvd_right _ _)),
     Int.natCast_dvd.mpr (pj.trans (Nat.gcd_dvd_right _ _))⟩).elim

private theorem gcd_mul_eq_of_coprime {m x y : ℕ} (h : (m.gcd x).Coprime (m.gcd y)) :
    m.gcd (x * y) = m.gcd x * m.gcd y := by
  apply Nat.dvd_antisymm (gcd_mul_dvd_mul_gcd m x y)
  exact Nat.dvd_gcd
    (h.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

theorem offset_content_eq_lcm {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    let G (j : Fin 4) := (e^2).gcd (directions a b j).natAbs
    offsetContent e a b = ((G 0).lcm (G 1)).lcm ((G 2).lcm (G 3)) := by
  intro G
  let d (j : Fin 4) := (directions a b j).natAbs
  have cop : Pairwise fun i j => (G i).Coprime (G j) := direction_contents_pairwise prim sq
  have h01 := cop (i := 0) (j := 1) (by decide)
  have h23 := cop (i := 2) (j := 3) (by decide)
  have cross : (G 0 * G 1).Coprime (G 2 * G 3) :=
    (Nat.Coprime.mul_right (cop (by decide : (0 : Fin 4) ≠ 2)) (cop (by decide : (0 : Fin 4) ≠ 3))).mul_left
      (Nat.Coprime.mul_right (cop (by decide : (1 : Fin 4) ≠ 2)) (cop (by decide : (1 : Fin 4) ≠ 3)))
  have product : (offsetProduct a b).natAbs = (d 0 * d 1) * (d 2 * d 3) := by
    simp [offsetProduct, d, directions, Int.natAbs_mul, mul_assoc]
  have g01 : (e^2).gcd (d 0 * d 1) = G 0 * G 1 := gcd_mul_eq_of_coprime h01
  have g23 : (e^2).gcd (d 2 * d 3) = G 2 * G 3 := gcd_mul_eq_of_coprime h23
  rw [h01.lcm_eq_mul, h23.lcm_eq_mul, cross.lcm_eq_mul, offsetContent, product]
  rw [gcd_mul_eq_of_coprime (by rwa [g01, g23]), g01, g23]

private theorem div_gcd_eq_div_lcm {m x y : ℕ} (hm : m ≠ 0) (hx : x ∣ m) (hy : y ∣ m) :
    (m / x).gcd (m / y) = m / (x.lcm y) := by
  have dx : m / x ∣ m := ⟨x, (Nat.div_mul_cancel hx).symm⟩
  have dy : m / y ∣ m := ⟨y, (Nat.div_mul_cancel hy).symm⟩
  have dg := (Nat.gcd_dvd_left (m / x) (m / y)).trans dx
  have eq := Nat.div_lcm_eq_div_gcd dx dy
  rw [Nat.div_div_self hx hm, Nat.div_div_self hy hm] at eq
  rw [eq, Nat.div_div_self dg hm]

theorem four_gcd_eq_div_content {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    fourGCD (offsetDens e a b) = e^2 / offsetContent e a b := by
  let G (j : Fin 4) := (e^2).gcd (directions a b j).natAbs
  have dvd (j : Fin 4) : G j ∣ e^2 := Nat.gcd_dvd_left _ _
  have den (j : Fin 4) : offsetDens e a b j = e^2 / G j := corner_den he _
  have nz : e^2 ≠ 0 := pow_ne_zero 2 he.ne'
  rw [fourGCD, den, den, den, den, div_gcd_eq_div_lcm nz (dvd 0) (dvd 1),
    div_gcd_eq_div_lcm nz (dvd 2) (dvd 3),
    div_gcd_eq_div_lcm nz (Nat.lcm_dvd (dvd 0) (dvd 1)) (Nat.lcm_dvd (dvd 2) (dvd 3)),
    offset_content_eq_lcm prim sq]

/-- An arithmetic sieve involving only the center and the four displacements. -/
theorem denominator_overlap_eq {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    denominatorOverlap (offsetDens e a b) = (offsetContent e a b).gcd (e^2 / offsetContent e a b) := by
  have center : cornerLCM (offsetDens e a b) = e^2 := (center_sq_eq_lcm_den he prim).symm
  have cd : offsetContent e a b ∣ e^2 := Nat.gcd_dvd_left _ _
  rw [denominatorOverlap, four_gcd_eq_div_content he prim sq, center,
    Nat.div_div_self cd (pow_ne_zero 2 he.ne'), Nat.gcd_comm]

#print axioms direction_contents_pairwise
#print axioms offset_content_eq_lcm
#print axioms four_gcd_eq_div_content
#print axioms denominator_overlap_eq

end MagicSquareCenter.OffsetProductOverlap
