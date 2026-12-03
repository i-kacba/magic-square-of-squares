import MagicSquareResearch.SeedOrbitGroup

/-! No positive multiple of an admissible unit-abscissa seed is infinity.
This follows from the same projective residue information as the ladder. -/

namespace MagicSquareCoupledAbscissa.SeedOrbit

private theorem residue_even {n : ℕ} (h : (n:ZMod 16)^2=0) : 2∣n := by
  have table : ∀ t : ZMod 16, t^2=0 → t.val%2=0 := by decide +kernel
  have E := table n h
  rw [ZMod.val_natCast] at E
  omega

private theorem half_zero {k : ℚ} (hk : 0<k) (Q : (curve k).Point)
    (xn : Q.xRep 0≠0) (hh : Q+Q=0) : Q=0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have D := double_xRep k (.some x y h)
    rw [hh] at D
    change x≠0 at xn
    change (x^2-k*1^2)^2*0=4*x*1*(x^2+k*1^2)*1 at D
    have z : 4*x*(x^2+k)=0 := by linear_combination -D
    exact ((mul_ne_zero (mul_ne_zero (by norm_num) xn) (by positivity)) z).elim

/-- All indices are genuine group multiples. If one vanishes, its index
is even. Halving it still gives infinity, as the ladder's numerator is a
unit modulo 16 and every finite two-torsion point has abscissa zero. -/
theorem nsmul_infinity_iff {a b : ℤ} (ha : 4∣a) (hb : Odd b) (ab : a*b≠0)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℕ) :
    n•P=0 ↔ n=0 := by
  refine ⟨?_,fun h => by simp [h]⟩
  have coord (m : ℕ) : Represents (ladder a b m.bits).1 (m•P) := by
    simpa only [index_bits] using (ladder_group ha hb P seedX m.bits).1
  have res (m : ℕ) : Residue (ladder a b m.bits).1 m := by
    simpa only [index_bits] using (ladder_residues a b ha hb m.bits).1
  have xn (m : ℕ) : (m•P).xRep 0≠0 := by
    intro hz
    obtain ⟨c,_,hx,_⟩ := coord m
    have bad : (ladder a b m.bits).1.1=0 := by exact_mod_cast (show ((ladder a b m.bits).1.1:ℚ)=0 by simpa [hz] using hx)
    have one := (res m).1
    exact (by decide : (0:ZMod 16)≠1) (by simpa [bad] using one)
  have pos : 0<coefficient a b := lt_of_le_of_ne (sq_nonneg _) (coefficient_ne_zero ab).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases zero : n=0
    · exact zero
    have Z := (denominator_zero_iff (coord n)).mpr h
    have E := (res n).2.symm
    rw [Z,Int.cast_zero] at E
    obtain ⟨m,hm⟩ := residue_even E
    have half : m•P+m•P=0 := by rw [←add_nsmul,show m+m=n by omega,h]
    have := ih m (by omega) (half_zero pos _ (xn m) half)
    omega

theorem seed_infinite_order {a b : ℤ} (ha : 4∣a) (hb : Odd b) (ab : a*b≠0)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) : addOrderOf P=0 :=
  (nsmul_infinity_iff ha hb ab P seedX _).mp (addOrderOf_nsmul_eq_zero P)

theorem ladder_denominator_zero_iff {a b : ℤ} (ha : 4∣a) (hb : Odd b) (ab : a*b≠0)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (bits : List Bool) :
    (ladder a b bits).1.2=0 ↔ index bits=0 :=
  (denominator_zero_iff (ladder_group ha hb P seedX bits).1).trans
    (nsmul_infinity_iff ha hb ab P seedX _)

#print axioms nsmul_infinity_iff
#print axioms seed_infinite_order
#print axioms ladder_denominator_zero_iff

end MagicSquareCoupledAbscissa.SeedOrbit
