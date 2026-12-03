import MagicSquareResearch.EdgeDenominatorTestsPadic

/-! Exact odd-prime square tests for opposite cells, including equal valuations. -/

namespace MagicSquareCenter.PrimeSlopes

variable {p : ℕ} [Fact p.Prime]

local notation "red" => PadicInt.toZMod (p := p)

/-- Both cells with displacement `d` from the common center `m` are squares. -/
def SquarePair (m d : ℤ_[p]) : Prop :=
  IsSquare (m + d) ∧ IsSquare (m - d)

private theorem red_prime_power {n : ℕ} (hn : n ≠ 0) : red ((p : ℤ_[p])^n) = 0 := by
  rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow hn]

private theorem padic_square_iff {x : ℤ_[p]} : IsSquare (x : ℚ_[p]) ↔ IsSquare x := by
  refine ⟨?_, fun h => h.map PadicInt.Coe.ringHom⟩
  intro h
  obtain ⟨r, hr⟩ := h.exists_sq
  have hn : ‖r‖^2 ≤ 1 := by rw [← norm_pow, ← hr]; exact PadicInt.norm_le_one x
  have hnr : ‖r‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp (by simpa using hn)
  refine (isSquare_iff_exists_sq x).mpr ⟨⟨r, hnr⟩, ?_⟩
  exact Subtype.ext hr

private theorem cancel_square {a b : ℤ_[p]} (ha : a ≠ 0) :
    IsSquare (a^2 * b) ↔ IsSquare b := by
  constructor
  · intro h
    apply padic_square_iff.mp
    have hh := (h.map PadicInt.Coe.ringHom).div (IsSquare.sq (a : ℚ_[p]))
    rw [map_mul, map_pow] at hh
    change IsSquare ((a : ℚ_[p])^2 * (b : ℚ_[p]) / (a : ℚ_[p])^2) at hh
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (PadicInt.coe_ne_zero.mpr ha))] at hh
  · exact (IsSquare.sq a).mul

theorem square_pair_scale {a m d : ℤ_[p]} (ha : a ≠ 0) :
    SquarePair (a^2*m) (a^2*d) ↔ SquarePair m d := by
  simp only [SquarePair, ← mul_add, ← mul_sub, cancel_square ha]

private theorem val_unit {x : ℤ_[p]} (hx : red x ≠ 0) : x.valuation = 0 := by
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  by_contra hn
  apply hx
  rw [PadicInt.unitCoeff_spec hx0, map_mul, red_prime_power hn, mul_zero]

theorem square_prime_power_unit (h2 : (2 : ZMod p) ≠ 0)
    {n : ℕ} {x : ℤ_[p]} (hx : red x ≠ 0) :
    IsSquare ((p : ℤ_[p])^n*x) ↔ Even n ∧ IsSquare (red x) := by
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hp0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have parity (hs : IsSquare ((p : ℤ_[p])^n*x)) : Even n := by
    obtain ⟨r, hr⟩ := hs.exists_sq
    have h := congrArg PadicInt.valuation hr
    rw [PadicInt.valuation_p_pow_mul n x hx0, val_unit hx, add_zero, PadicInt.valuation_pow] at h
    exact ⟨r.valuation, by omega⟩
  have hcancel (hn : Even n) : IsSquare ((p : ℤ_[p])^n*x) ↔ IsSquare (red x) := by
    obtain ⟨r, hr⟩ := hn
    rw [hr, ← two_mul, mul_comm 2 r, pow_mul, cancel_square (pow_ne_zero _ hp0)]
    exact MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 hx
  exact ⟨fun h => ⟨parity h, (hcancel (parity h)).mp h⟩, fun h => (hcancel h.1).mpr h.2⟩

/-- A nonzero p-adic integer is a square precisely when its valuation is even
and its unit coefficient is a square in the residue field. -/
theorem square_iff_unit_coeff (h2 : (2 : ZMod p) ≠ 0) {x : ℤ_[p]} (hx : x ≠ 0) :
    IsSquare x ↔ Even x.valuation ∧ IsSquare (red (PadicInt.unitCoeff hx : ℤ_[p])) := by
  have h := square_prime_power_unit h2 (n := x.valuation)
    (((PadicInt.unitCoeff hx).isUnit.map red).ne_zero)
  rw [mul_comm, ← PadicInt.unitCoeff_spec hx] at h
  exact h

theorem square_pair_below (h2 : (2 : ZMod p) ≠ 0) (hneg : IsSquare (-1 : ZMod p))
    {k j : ℕ} {u : ℤ_[p]} (hu : red u ≠ 0) (hlt : j < 2*k) :
    SquarePair ((p : ℤ_[p])^(2*k)) ((p : ℤ_[p])^j*u) ↔
      Even j ∧ IsSquare (red u) := by
  let c : ℤ_[p] := (p : ℤ_[p])^(2*k-j)
  have hc : red c = 0 := red_prime_power (by omega)
  have eq : (p : ℤ_[p])^(2*k) = (p : ℤ_[p])^j*c := by
    dsimp [c]
    rw [← pow_add, show j+(2*k-j)=2*k by omega]
  have hp : red (c+u) = red u := by simp [hc]
  have hm : red (c-u) = -red u := by simp [hc]
  have hp0 : red (c+u) ≠ 0 := by rwa [hp]
  have hm0 : red (c-u) ≠ 0 := by rw [hm]; exact neg_ne_zero.mpr hu
  rw [SquarePair, eq, ← mul_add, ← mul_sub,
    square_prime_power_unit h2 hp0, square_prime_power_unit h2 hm0, hp, hm]
  exact ⟨And.left, fun h => ⟨h, h.1, by simpa only [neg_one_mul] using hneg.mul h.2⟩⟩

/-- At the center valuation the common square power cancels exactly. -/
theorem square_pair_at (k : ℕ) (u : ℤ_[p]) :
    SquarePair ((p : ℤ_[p])^(2*k)) ((p : ℤ_[p])^(2*k)*u) ↔ SquarePair 1 u := by
  rw [mul_comm 2 k, pow_mul]
  simpa only [mul_one] using
    (square_pair_scale (p := p) (m := 1) (d := u)
      (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))))

theorem square_pair_above (h2 : (2 : ZMod p) ≠ 0)
    {k j : ℕ} (u : ℤ_[p]) (hlt : 2*k < j) :
    SquarePair ((p : ℤ_[p])^(2*k)) ((p : ℤ_[p])^j*u) := by
  let c : ℤ_[p] := (p : ℤ_[p])^(j-2*k)*u
  have hc : red c = 0 := by
    dsimp [c]
    rw [map_mul, red_prime_power (by omega), zero_mul]
  have eq : (p : ℤ_[p])^j*u = (p : ℤ_[p])^(2*k)*c := by
    dsimp [c]
    rw [← mul_assoc, ← pow_add, show 2*k+(j-2*k)=j by omega]
  rw [eq, square_pair_at]
  have hp : red (1+c) = 1 := by simp [hc]
  have hm : red (1-c) = 1 := by simp [hc]
  exact ⟨(MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 (hp ▸ one_ne_zero)).mpr
      (hp ▸ IsSquare.one),
    (MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 (hm ▸ one_ne_zero)).mpr
      (hm ▸ IsSquare.one)⟩

end MagicSquareCenter.PrimeSlopes
