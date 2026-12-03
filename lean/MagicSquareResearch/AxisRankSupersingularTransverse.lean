import MagicSquareResearch.AxisRankSupersingular

/-! The leading term of a transverse axis relation. The local input is a single
additive map on the subgroup containing the two endpoint differences.

For the physical axis, write xᵢ = m+iS, s = vₚ(S), h = vₚ(y₀). Here is the local
calculation supplying that input. If s > 2h, equality of the curve equations
modulo pˢ gives yᵢ² ≡ y₀². Orient each endpoint so that yᵢ/y₀ ≡ 1 mod p.
The slope λ of the chord for Pᵢ−P₀ is (yᵢ+y₀)/(iS), of valuation h−s.
The sum has X = λ²−xᵢ−m and Y = λ(xᵢ−X)−yᵢ. Thus vₚ(X) = −2(s−h) and
−X/Y ≡ iS/(2y₀) modulo p^(s−h+1). The parameter on E_(s−h) modulo
E_(s−h+1) is additive, giving opposite nonzero endpoint residues.

With h = 0 the nonzero coefficient sum r kills the center modulo E_s,
so 12P₀ lies in E_s. If h > 0, the good reduction has m = 0 or ±D modulo p.
The numerator (m²+D²)² in X(2P₀) is a unit. Consequently 2P₀ has depth h,
and multiplying by any of 1, 2, 3 or 6 preserves this depth for p ≥ 7.
If s > 2h, the relation would put rP₀ in E_(s−h), contradicting that depth.
This gives s ≤ 2vₚ(B(12P₀)) when 12P₀ is finite, where X=A/B² is reduced.
The Lean statements below take the graded parameters as input. -/

namespace MagicSquareAxisRankSupersingular

private theorem abs_mod_two (x : ℤ) : |x| % 2 = x % 2 := by
  rcases abs_choice x with h | h <;> omega

/-- If the graded parameters of the endpoint differences are opposite nonzero
residues, a relation of coefficient magnitudes 1, 2, 3 cannot sum to zero
on the coefficients. Its reduction kills the center by 2, 4, or 6. -/
theorem transverse_order {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (red : A →+ B)
    (H : AddSubgroup A) (inKernel : H ≤ red.ker) (t : H →+ ZMod p)
    (P : A) (u v : H) (opposite : t u = -t v) (unit : t v ≠ 0)
    (a b c : ℤ) (weight : |a|+|b|+|c|=6) (different : a ≠ c)
    (relation : a • (P + (u:A)) + b • P + c • (P + (v:A))=0) :
    a+b+c ≠ 0 ∧ (2 • red P = 0 ∨ 4 • red P = 0 ∨ 6 • red P = 0) := by
  have split : (a+b+c) • P + ((a • u + c • v : H) : A) = 0 := by
    rw [← relation]
    simp only [add_zsmul, zsmul_add, AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
    abel
  have bounds := abs_nonneg b
  have loA := neg_abs_le a
  have hiA := le_abs_self a
  have loB := neg_abs_le b
  have hiB := le_abs_self b
  have loC := neg_abs_le c
  have hiC := le_abs_self c
  have nz : a+b+c ≠ 0 := by
    intro z
    rw [z, zero_smul, zero_add] at split
    have inH : a • u + c • v = 0 := Subtype.ext split
    have E := congrArg t inH
    simp only [map_add, map_zsmul, map_zero, opposite, zsmul_eq_mul] at E
    have product : (((c-a : ℤ) : ZMod p)) * t v = 0 := by
      push_cast
      linear_combination E
    have divisor := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp product).resolve_right unit)
    have low := Int.natAbs_le_of_dvd_ne_zero divisor (sub_ne_zero.mpr different.symm)
    have high : (c-a).natAbs ≤ 6 := by omega
    simpa using (show ¬ p ≤ (c-a).natAbs by omega) (by simpa using low)
  have reduced : (a+b+c) • red P = 0 := by
    have K : red ((a • u+c • v : H):A) = 0 := inKernel (a • u+c • v).property
    simpa only [map_add, map_zsmul, map_zero, K, add_zero] using congrArg red split
  have kill (n : ℕ) (h : a+b+c = (n:ℤ) ∨ a+b+c = -(n:ℤ)) : n • red P=0 := by
    rcases h with pos | neg
    · simpa only [pos, natCast_zsmul] using reduced
    · simpa only [neg, neg_zsmul, natCast_zsmul, neg_eq_zero] using reduced
  have pa := abs_mod_two a
  have pb := abs_mod_two b
  have pc := abs_mod_two c
  have possibilities : (a+b+c=2 ∨ a+b+c= -2) ∨
      (a+b+c=4 ∨ a+b+c= -4) ∨ (a+b+c=6 ∨ a+b+c= -6) := by omega
  exact ⟨nz, possibilities.imp (kill 2) (fun h => h.imp (kill 4) (kill 6))⟩

/-- A transverse axis relation is impossible on a nonzero reduced double for p = 19 mod 24. -/
theorem no_transverse_relation {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p % 24 = 19) {A : Type*} [AddCommGroup A] (red : A →+ (curve D).Point)
    (H : AddSubgroup A) (inKernel : H ≤ red.ker) (t : H →+ ZMod p)
    (P : A) (doubled : red P ∈ (doubling D).range) (finite : red P ≠ 0)
    (u v : H) (opposite : t u = -t v) (unit : t v ≠ 0)
    (a b c : ℤ) (weight : |a|+|b|+|c|=6) (different : a ≠ c) :
    a • (P + (u:A)) + b • P + c • (P + (v:A)) ≠ 0 := by
  intro relation
  have obstruct := nonzero_double_not_killed_by_twelve hD hp doubled finite
  obtain ⟨_, k | k | k⟩ := transverse_order (by omega) red H inKernel t P u v opposite unit
    a b c weight different relation
  · exact obstruct (by rw [show (12:ℕ)=6*2 by decide, mul_smul, k]; exact nsmul_zero ..)
  · exact obstruct (by rw [show (12:ℕ)=3*4 by decide, mul_smul, k]; exact nsmul_zero ..)
  · exact obstruct (by rw [show (12:ℕ)=2*6 by decide, mul_smul, k]; exact nsmul_zero ..)

#print axioms transverse_order
#print axioms no_transverse_relation

end MagicSquareAxisRankSupersingular
