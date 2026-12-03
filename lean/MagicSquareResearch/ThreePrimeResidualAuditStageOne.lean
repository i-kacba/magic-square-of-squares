import MagicSquareResearch.ThreePrimeResidualAuditReduction

/-! Universal exceptional-edge inequalities for the actual four signed columns. -/
namespace ThreePrimeResidual.AuditStageOne

open ThreePrimeResidual

theorem swap_edges {R : Type*} [Ring R] {a b c d : R} (h : Layout a b c d) :
    Layout a b d c := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  refine ⟨u,-v,hu,?_,?_,?_⟩
  · rcases hv with e|e <;> simp [e,PM]
  · simpa only [sub_eq_add_neg] using hd
  · simpa only [sub_neg_eq_add] using hc

theorem opposite_zero {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d)
    (hz : c = 0 ∨ d = 0) : PM a b :=
  hz.elim (edge_zero h) (edge_zero (swap_edges h))

private theorem pm_flip_left {R : Type*} [Ring R] {x y : R} (h : PM x y) : PM (-x) y := by
  rcases h with e|e <;> simp [e,PM]

private theorem pm_trans {R : Type*} [Ring R] {x y z : R} (h : PM x y) (k : PM y z) :
    PM x z := by
  rcases h with h|h <;> rw [h] <;> first | exact k | exact pm_flip_left k

private theorem aligned_corner {R : Type*} [CommRing R] (f : G →+* R)
    {w A x : G} (kill : f (star A)^2 = 0) (h : w=A*x ∨ star w=A*x) :
    PM (diff f w) (f A^2*f x^2) := by
  rcases h with e|e
  · exact Or.inl (by simp [e,diff,star_mul,mul_pow,kill])
  · have e' : w=star (A*x) := by rw [← e,star_star]
    exact Or.inr (by simp [e',diff,star_mul,mul_pow,kill,mul_comm])

/-- The factor left after cancelling the common factor of the two aligned corners. -/
theorem edge_phase {s : ℕ} (f : G →+* ZMod (s^2)) {w0 w1 w2 w3 A x : G}
    (h : Layout (offset w0) (offset w1) (offset w2) (offset w3))
    (h0 : w0=A*x ∨ star w0=A*x) (h1 : w1=A*star x ∨ star w1=A*star x)
    (he : diff f w2=0 ∨ diff f w3=0) (kill : f (star A)^2=0)
    (unit : IsUnit (f A)) : PM (f (x^2)) (f (star (x^2))) := by
  have H := opposite_zero (layout_diff h f) he
  have K := pm_trans (pm_trans (ThreePrimeResidual.pm_symm (aligned_corner f kill h0)) H)
    (aligned_corner f kill h1)
  apply pm_cancel (unit.pow 2)
  simpa only [map_pow,star_pow,mul_comm] using K

/-- Component nonvanishing for powers with at least two copies of the
killed split prime and unit complementary factors. -/
theorem axes_of_factor {u : ℕ} (hu : u.Prime) {z w : G} (U : Component u z)
    (m : ℕ) (hm : 0 < m) (uw : IsUnit (U.f (star w))) :
    (((z^m*w)^2).re ≠ 0 ∧ ((z^m*w)^2).im ≠ 0) := by
  let _ : NeZero u := ⟨hu.ne_zero⟩
  apply coords_nonzero U.f _ _ hu.one_lt
  · have kill : (U.f z ^ m)^2 = 0 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,U.kill,zero_pow hm.ne']
    simp [map_mul,map_pow,mul_pow,kill]
  · simpa only [star_pow,star_mul,map_pow,map_mul] using
      (uw.mul (U.other.pow m)).pow 2

/-- The strict bound holds in either edge order. The reduced factor's
norm is the squared complement divided by the aligned corner content. -/
theorem edge_bound {s : ℕ} (hs : s.Prime) (so : s % 2 = 1)
    (f : G →+* ZMod (s^2)) {w0 w1 w2 w3 A x : G}
    (h : Layout (offset w0) (offset w1) (offset w2) (offset w3))
    (h0 : w0=A*x ∨ star w0=A*x) (h1 : w1=A*star x ∨ star w1=A*star x)
    (he : diff f w2=0 ∨ diff f w3=0) (kill : f (star A)^2=0)
    (unit : IsUnit (f A)) (free : ¬ (s:ℤ) ∣ normZ x)
    (nz : (x^2).re ≠ 0 ∧ (x^2).im ≠ 0) : (s:ℤ)^4 < 2*normZ x := by
  have B := edge_height hs so free nz (diff_coords hs so f (edge_phase f h h0 h1 he kill unit))
  have odd : Odd ((s:ℤ)^4) := (by exact_mod_cast Nat.odd_iff.mpr so : Odd (s:ℤ)).pow
  obtain ⟨k,hk⟩ := odd
  omega

#print axioms edge_bound
end ThreePrimeResidual.AuditStageOne
