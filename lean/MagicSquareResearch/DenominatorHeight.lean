import MagicSquareResearch.Primitive
import Mathlib.Data.Rat.Lemmas

/-! Primitive center height recovered from two normalized corner offsets. -/

namespace MagicSquareCenter

def normalizedCorner (e : ℕ) (d : ℤ) : ℚ := (d : ℚ)/(e:ℚ)^2

theorem corner_den {e : ℕ} (he : 0 < e) (d : ℤ) :
    (normalizedCorner e d).den = e^2 / (e^2).gcd d.natAbs := by
  let m := e^2
  have hm : m ≠ 0 := pow_ne_zero _ he.ne'
  have eq : normalizedCorner e d = Rat.divInt d (m : ℤ) := by
    simp [normalizedCorner,m,Rat.divInt_eq_div]
  rw [eq,Rat.divInt_ofNat,Rat.den_mkRat,if_neg hm]

/-- The projective point of a primitive grid determines its integral scale
from the two corner-offset denominators alone. -/
theorem center_sq_eq_lcm_den {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) :
    e^2 = (normalizedCorner e a).den.lcm (normalizedCorner e b).den := by
  have cop : Nat.Coprime ((e^2).gcd a.natAbs) ((e^2).gcd b.natAbs) := by
    apply Nat.coprime_of_dvd'
    intro p hp hx hy
    have pe := hp.dvd_of_dvd_pow (hx.trans (Nat.gcd_dvd_left _ _))
    exfalso
    apply primitive_center_prime_not_dvd_both_offsets prim hp pe
    have ha := hx.trans (Nat.gcd_dvd_right _ _)
    have hb := hy.trans (Nat.gcd_dvd_right _ _)
    exact ⟨Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩
  rw [corner_den he,corner_den he,Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),cop.gcd_eq_one,Nat.div_one]

theorem center_le_of_corner_den_le {e B : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (ha : (normalizedCorner e a).den ≤ B) (hb : (normalizedCorner e b).den ≤ B) :
    e ≤ B := by
  have L := center_sq_eq_lcm_den he prim
  have h := Nat.le_of_dvd (Nat.mul_pos (normalizedCorner e a).den_pos (normalizedCorner e b).den_pos)
    (Nat.lcm_dvd_mul (normalizedCorner e a).den (normalizedCorner e b).den)
  rw [← L] at h
  have k := h.trans (Nat.mul_le_mul ha hb)
  nlinarith

theorem primitive_normalized_injective {e f : ℕ} {a b c d : ℤ} (he : 0 < e) (hf : 0 < f)
    (p : Primitive (grid ((e:ℤ)^2) a b)) (q : Primitive (grid ((f:ℤ)^2) c d))
    (hu : normalizedCorner e a = normalizedCorner f c)
    (hv : normalizedCorner e b = normalizedCorner f d) : e = f ∧ a = c ∧ b = d := by
  have sq := center_sq_eq_lcm_den he p
  rw [hu,hv,← center_sq_eq_lcm_den hf q] at sq
  have ef : e = f := by nlinarith
  subst f
  have eq (x y : ℤ) (h : normalizedCorner e x = normalizedCorner e y) : x = y := by
    unfold normalizedCorner at h
    have ne : (e:ℚ)^2 ≠ 0 := by positivity
    exact_mod_cast (div_left_inj' ne).mp h
  exact ⟨rfl,eq _ _ hu,eq _ _ hv⟩

#print axioms center_sq_eq_lcm_den
#print axioms center_le_of_corner_den_le
#print axioms primitive_normalized_injective

end MagicSquareCenter
