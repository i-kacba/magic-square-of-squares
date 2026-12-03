import MagicSquareResearch.Corner5544Pairing

/-! Tangent symbols at good primes, directly on primitive integral conic points. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544

private def nz (p : ℕ) (u : ℤ) := (u : ZMod p) ≠ 0

private theorem val_unit {p : ℕ} {u : ℤ} (h : nz p u) : vp p u = 0 := by
  exact padicValInt.eq_zero_of_not_dvd (fun hd =>
    h ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hd))

private theorem unit_ne_zero {p : ℕ} {u : ℤ} (h : nz p u) : u ≠ 0 :=
  fun eq => h (by simp [eq])

private theorem overlap {K : Type*} [Field K] {a b c u v w x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : a*u^2+b*v^2+c*w^2=0) (hx : a*x^2+b*y^2+c*z^2=0)
    (hU : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (hX : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    u*x ≠ 0 ∨ v*y ≠ 0 ∨ w*z ≠ 0 := by
  by_contra! h
  rcases mul_eq_zero.mp h.1 with h0 | h0 <;>
    rcases mul_eq_zero.mp h.2.1 with h1 | h1 <;>
    rcases mul_eq_zero.mp h.2.2 with h2 | h2 <;> simp_all

theorem tangent_parity_at_coordinate {p : ℕ} [Fact p.Prime] {a b c u v w x y z : ℤ}
    (h2 : nz p 2) (ha : nz p a) (hbc : -b*c ≠ 0)
    (hu : a*u^2+b*v^2+c*w^2=0) (hx : a*x^2+b*y^2+c*z^2=0)
    (hux : nz p (u*x)) (hl : a*u*x+b*v*y+c*w*z ≠ 0) :
    vp p (a*u*x+b*v*y+c*w*z) % 2 =
      if ((a*u*x+b*v*y+c*w*z:ℤ):ZMod p) = 0 then vp p (-b*c) % 2 else 0 := by
  let L := a*u*x+b*v*y+c*w*z
  let R := L-2*a*u*x
  let D := v*z-w*y
  change vp p L % 2 = if (L:ZMod p) = 0 then vp p (-b*c) % 2 else 0
  by_cases hL : nz p L
  · rw [if_neg hL,val_unit hL]
  have zl : (L : ZMod p) = 0 := not_ne_iff.mp hL
  rw [if_pos zl]
  have ur : nz p R := by
    change ((L-2*a*u*x:ℤ):ZMod p) ≠ 0
    push_cast
    rw [zl,zero_sub,neg_ne_zero]
    change (↑(2:ℤ):ZMod p) ≠ 0 at h2
    change (↑(u*x:ℤ):ZMod p) ≠ 0 at hux
    push_cast at h2 hux
    rw [mul_assoc (2*a:ZMod p)]
    exact mul_ne_zero (mul_ne_zero h2 ha) hux
  have eq : L*R = (-b*c)*D^2 := by
    dsimp [R,L,D]
    linear_combination (b*y^2+c*z^2)*hu - a*u^2*hx
  have d0 : D ≠ 0 := by
    intro ez
    exact mul_ne_zero hl (unit_ne_zero ur) (by simpa [ez] using eq)
  have vv := congrArg (padicValInt p) eq
  change padicValInt p (L*R) = padicValInt p ((-b*c)*D^2) at vv
  rw [padicValInt.mul hl (unit_ne_zero ur),padicValInt.mul hbc (pow_ne_zero _ d0),
    pow_two,padicValInt.mul d0 d0] at vv
  change vp p L + vp p R = vp p (-b*c) + (vp p D + vp p D) at vv
  rw [val_unit ur,add_zero] at vv
  omega

private theorem even_tangent_at_coordinate {p : ℕ} [Fact p.Prime] {a b c u v w x y z : ℤ}
    (h2 : nz p 2) (ha : nz p a) (hb : nz p b) (hc : nz p c)
    (hu : a*u^2+b*v^2+c*w^2=0) (hx : a*x^2+b*y^2+c*z^2=0)
    (hux : nz p (u*x)) (hl : a*u*x+b*v*y+c*w*z ≠ 0) :
    Even (vp p (a*u*x+b*v*y+c*w*z)) := by
  have bc : nz p (-b*c) := by
    change (((-b*c:ℤ):ZMod p)) ≠ 0
    push_cast
    exact mul_ne_zero (neg_ne_zero.mpr hb) hc
  have h := tangent_parity_at_coordinate h2 ha (unit_ne_zero bc) hu hx hux hl
  rw [val_unit bc] at h
  exact Nat.even_iff.mpr (by simpa using h)

def quad (c u : Fin 3 → ℤ) := c 0*u 0^2+c 1*u 1^2+c 2*u 2^2
def polar (c u v : Fin 3 → ℤ) := c 0*u 0*v 0+c 1*u 1*v 1+c 2*u 2*v 2
def PrimitiveAt (p : ℕ) (u : Fin 3 → ℤ) : Prop := ∃ j, (u j : ZMod p) ≠ 0

private theorem primitive_cases {p : ℕ} {u : Fin 3 → ℤ} (h : PrimitiveAt p u) :
    nz p (u 0) ∨ nz p (u 1) ∨ nz p (u 2) := by
  obtain ⟨i,hi⟩ := h
  fin_cases i <;> tauto

/-- Two primitive points of a unit diagonal conic give an even tangent
valuation at every odd prime, as long as the tangent value is nonzero. -/
theorem conic_even {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {c u v : Fin 3 → ℤ} (hc : ∀ j, (c j : ZMod p) ≠ 0)
    (hu : quad c u = 0) (hv : quad c v = 0)
    (pu : PrimitiveAt p u) (pv : PrimitiveAt p v) (hn : polar c u v ≠ 0) :
    Even (vp p (polar c u v)) := by
  have red (w : Fin 3 → ℤ) (hw : quad c w = 0) :
      (c 0:ZMod p)*(w 0:ZMod p)^2 + (c 1:ZMod p)*(w 1:ZMod p)^2 +
      (c 2:ZMod p)*(w 2:ZMod p)^2 = 0 := by
    have eq := congrArg (fun n : ℤ => (n:ZMod p)) hw
    simpa [quad] using eq
  have h := overlap (hc 0) (hc 1) (hc 2) (red u hu) (red v hv)
    (primitive_cases pu) (primitive_cases pv)
  have two : nz p 2 := by simpa [nz] using h2
  unfold quad at hu hv
  unfold polar at hn ⊢
  rcases h with h | h | h
  · apply even_tangent_at_coordinate two (hc 0) (hc 1) (hc 2) hu hv _ hn
    simpa [nz] using h
  · rw [show c 0*u 0*v 0 + c 1*u 1*v 1 + c 2*u 2*v 2 =
        c 1*u 1*v 1 + c 2*u 2*v 2 + c 0*u 0*v 0 by ring] at hn ⊢
    apply even_tangent_at_coordinate two (hc 1) (hc 2) (hc 0)
      (by linear_combination hu) (by linear_combination hv) _ hn
    simpa [nz] using h
  · rw [show c 0*u 0*v 0 + c 1*u 1*v 1 + c 2*u 2*v 2 =
        c 2*u 2*v 2 + c 0*u 0*v 0 + c 1*u 1*v 1 by ring] at hn ⊢
    apply even_tangent_at_coordinate two (hc 2) (hc 0) (hc 1)
      (by linear_combination hu) (by linear_combination hv) _ hn
    simpa [nz] using h

/-- At odd p the arithmetic Hilbert formula for an even valuation and a unit is one. -/
theorem hilbert_even_unit {p : ℕ} {L k : ℤ} (hp : p ≠ 2)
    (he : Even (vp p L)) (hk : (k : ZMod p) ≠ 0) : hilbertFormula p L k = 1 := by
  obtain ⟨n,he⟩ := he
  simp only [hilbertFormula,if_neg hp,val_unit hk,pow_zero,mul_zero,zero_mul,Nat.cast_zero,
    mul_one,he]
  split <;> simp [pow_add,← mul_pow] <;> rfl

#print axioms conic_even
#print axioms hilbert_even_unit

end MagicSquareRank5544

