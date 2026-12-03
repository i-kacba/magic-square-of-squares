import MagicSquareResearch.CenterSmallPrimeCritical
import MagicSquareResearch.SmallCenterDirections

/-! Exact local criteria for an exceptional grid displacement and necessary
depth restrictions on a primitive integer square grid. -/

namespace MagicSquareCenter.PrimeSlopes

variable {p : ℕ} [Fact p.Prime]

local notation "red" => PadicInt.toZMod (p := p)

/-- The nine integer cells, viewed in the p-adic integers, are squares. -/
def PadicGridSquare (p : ℕ) [Fact p.Prime] (e : ℕ) (a b : ℤ) : Prop :=
  ∀ i j, IsSquare (grid ((e : ℤ)^2) a b i j : ℤ_[p])

theorem grid_padic_iff_pairs {e : ℕ} {a b : ℤ} :
    PadicGridSquare p e a b ↔
      ∀ i, SquarePair ((e : ℤ_[p])^2) (directions a b i : ℤ_[p]) := by
  constructor
  · intro h i
    fin_cases i <;> constructor
    · simpa [grid, directions] using h 0 0
    · simpa [grid, directions] using h 2 2
    · simpa [grid, directions] using h 0 2
    · simpa [grid, directions] using h 2 0
    · convert h 2 1 using 1; simp [grid, directions]; ring
    · convert h 0 1 using 1; simp [grid, directions]; ring
    · convert h 1 2 using 1; simp [grid, directions]; ring
    · convert h 1 0 using 1; simp [grid, directions]; ring
  · intro h i j
    fin_cases i <;> fin_cases j
    · simpa [grid, directions] using (h 0).1
    · convert (h 2).2 using 1; simp [grid, directions]; ring
    · simpa [grid, directions] using (h 1).1
    · convert (h 3).2 using 1; simp [grid, directions]; ring
    · simpa [grid] using IsSquare.sq (e : ℤ_[p])
    · convert (h 3).1 using 1; simp [grid, directions]; ring
    · simpa [grid, directions] using (h 1).2
    · convert (h 2).1 using 1; simp [grid, directions]; ring
    · simpa [grid, directions] using (h 0).2

private theorem unit_pair_iff (h2 : (2 : ZMod p) ≠ 0) (hn : IsSquare (-1 : ZMod p))
    {m d : ℤ_[p]} (hm : red m = 0) (hd : red d ≠ 0) :
    SquarePair m d ↔ IsSquare (red d) := by
  have hp : red (m+d) = red d := by simp [hm]
  have hs : red (m-d) = -red d := by simp [hm]
  have hpn : red (m+d) ≠ 0 := by rwa [hp]
  have hsn : red (m-d) ≠ 0 := by rw [hs]; exact neg_ne_zero.mpr hd
  rw [SquarePair, MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 hpn,
    MagicSquares.Witness.EdgeSieve.edge_unit_square_iff h2 hsn, hp, hs]
  exact ⟨And.left, fun h => ⟨h, by simpa only [neg_one_mul] using hn.mul h⟩⟩

private theorem normalize {e : ℕ} {d : ℤ} (he : e ≠ 0) (hd : d ≠ 0) :
    ∃ (E : ℤ_[p]ˣ) (u : ℤ_[p]), red u ≠ 0 ∧
      (e : ℤ_[p]) = (E : ℤ_[p]) * (p : ℤ_[p])^(padicValNat p e) ∧
      (d : ℤ_[p]) = (E : ℤ_[p])^2 * ((p : ℤ_[p])^(padicValInt p d)*u) := by
  have he0 : (e : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hd0 : (d : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hd
  let E := PadicInt.unitCoeff he0
  let D := PadicInt.unitCoeff hd0
  let U := D / E^2
  have ve : (e : ℤ_[p]).valuation = padicValNat p e := by
    have h := Padic.valuation_natCast (p := p) e
    simpa only [← PadicInt.coe_natCast, PadicInt.valuation_coe, Nat.cast_inj] using h
  have vd : (d : ℤ_[p]).valuation = padicValInt p d := by
    have h := Padic.valuation_intCast (p := p) d
    simpa only [← PadicInt.coe_intCast, PadicInt.valuation_coe, Nat.cast_inj] using h
  refine ⟨E, (U : ℤ_[p]), (U.isUnit.map red).ne_zero,
    by simpa only [ve] using PadicInt.unitCoeff_spec he0, ?_⟩
  have hu : (E : ℤ_[p])^2 * (U : ℤ_[p]) = (D : ℤ_[p]) := by
    change ((E^2 * U : ℤ_[p]ˣ) : ℤ_[p]) = _
    congr 1
    simp [U, div_eq_mul_inv, mul_comm, mul_left_comm]
  calc
    (d : ℤ_[p]) = (D : ℤ_[p]) * (p : ℤ_[p])^(padicValInt p d) := by
      simpa only [vd] using PadicInt.unitCoeff_spec hd0
    _ = (E : ℤ_[p])^2 * ((p : ℤ_[p])^(padicValInt p d) * (U : ℤ_[p])) := by
      rw [← hu]
      ac_rfl

/-- With one exceptional direction, the other six off-center cells are
controlled exactly by their three nonzero residues. The depth test on the
remaining pair includes every lift, including the critical depth. -/
theorem grid_exception_iff (h2 : (2 : ZMod p) ≠ 0) (hn : IsSquare (-1 : ZMod p))
    {e : ℕ} {a b : ℤ} {i : Fin 4} (he : e ≠ 0) (hediv : p ∣ e)
    (hi : directions a b i ≠ 0)
    (hunit : ∀ l ≠ i, (directions a b l : ZMod p) ≠ 0) :
    let k := padicValNat p e
    let j := padicValInt p (directions a b i)
    ∃ (E : ℤ_[p]ˣ) (u : ℤ_[p]), red u ≠ 0 ∧
      (e : ℤ_[p]) = (E : ℤ_[p]) * (p : ℤ_[p])^k ∧
      (directions a b i : ℤ_[p]) = (E : ℤ_[p])^2 * ((p : ℤ_[p])^j*u) ∧
      (PadicGridSquare p e a b ↔
        (∀ l ≠ i, IsSquare (directions a b l : ZMod p)) ∧
        ((j < 2*k ∧ Even j ∧ IsSquare (red u)) ∨
          (j = 2*k ∧ SquarePair 1 u) ∨ 2*k < j)) := by
  dsimp only
  let k := padicValNat p e
  let j := padicValInt p (directions a b i)
  obtain ⟨E, u, hu, heq, hdq⟩ := normalize (p := p) he hi
  refine ⟨E, u, hu, heq, hdq, ?_⟩
  have hm : red ((e : ℤ_[p])^2) = 0 := by
    rw [map_pow, map_natCast, (ZMod.natCast_eq_zero_iff e p).mpr hediv, zero_pow two_ne_zero]
  have other {l : Fin 4} (hl : l ≠ i) :
      SquarePair ((e : ℤ_[p])^2) (directions a b l : ℤ_[p]) ↔
        IsSquare (directions a b l : ZMod p) := by
    have hl0 : red (directions a b l : ℤ_[p]) ≠ 0 := by simpa using hunit l hl
    simpa using unit_pair_iff h2 hn hm hl0
  have ex :
      SquarePair ((e : ℤ_[p])^2) (directions a b i : ℤ_[p]) ↔
        SquarePair ((p : ℤ_[p])^(2*k)) ((p : ℤ_[p])^j*u) := by
    rw [heq, hdq, mul_pow, ← pow_mul, Nat.mul_comm (padicValNat p e) 2]
    exact square_pair_scale E.ne_zero
  have depth : SquarePair ((p : ℤ_[p])^(2*k)) ((p : ℤ_[p])^j*u) ↔
      (j < 2*k ∧ Even j ∧ IsSquare (red u)) ∨
      (j = 2*k ∧ SquarePair 1 u) ∨ 2*k < j := by
    rcases lt_trichotomy j (2*k) with h | h | h
    · simpa [h, h.ne, not_lt_of_ge h.le] using square_pair_below h2 hn hu h
    · simp [h, square_pair_at]
    · simp [not_lt_of_ge h.le, h.ne', h, square_pair_above h2 u h]
  rw [grid_padic_iff_pairs]
  constructor
  · intro h
    exact ⟨fun l hl => (other hl).mp (h l), (ex.trans depth).mp (h i)⟩
  · rintro ⟨hrest, hi⟩ l
    by_cases hl : l = i
    · subst l
      exact (ex.trans depth).mpr hi
    · exact (other hl).mpr (hrest l hl)

/-- Once a direction vanishes modulo p, the other three square classes
are determined by one corner class. An exceptional edge also uses that 2
is a square. Thus corner and edge have the same residual input at 17. -/
theorem other_square_directions_iff {a b : ℤ} {i : Fin 4}
    (hn : IsSquare (-1 : ZMod p))
    (h2 : i ≠ 0 → i ≠ 1 → IsSquare (2 : ZMod p))
    (hi : (directions a b i : ZMod p) = 0) :
    (∀ l ≠ i, IsSquare (directions a b l : ZMod p)) ↔
      IsSquare (if i = 0 then (b : ZMod p) else (a : ZMod p)) := by
  have neg {t : ZMod p} (h : IsSquare t) : IsSquare (-t) :=
    by simpa only [neg_one_mul] using hn.mul h
  fin_cases i
  · have ha : (a : ZMod p) = 0 := by simpa [directions] using hi
    constructor
    · intro h
      simpa [directions] using h 1 (by decide)
    · intro h l hl
      have hb : IsSquare (b : ZMod p) := by simpa using h
      fin_cases l
      · exact (hl rfl).elim
      · simpa [directions] using hb
      · simpa [directions, ha] using hb
      · simpa [directions, ha] using neg hb
  · have hb : (b : ZMod p) = 0 := by simpa [directions] using hi
    constructor
    · intro h
      simpa [directions] using h 0 (by decide)
    · intro h l hl
      have ha : IsSquare (a : ZMod p) := by simpa using h
      fin_cases l
      · simpa [directions] using ha
      · exact (hl rfl).elim
      · simpa [directions, hb] using ha
      · simpa [directions, hb] using ha
  · have hb : (b : ZMod p) = -(a : ZMod p) := by
      have hab : (a : ZMod p) + (b : ZMod p) = 0 := by simpa [directions] using hi
      linear_combination hab
    constructor
    · intro h
      simpa [directions] using h 0 (by decide)
    · intro h l hl
      have ha : IsSquare (a : ZMod p) := by simpa using h
      fin_cases l
      · simpa [directions] using ha
      · simpa [directions, hb] using neg ha
      · exact (hl rfl).elim
      · simpa [directions, hb, two_mul] using (h2 (by decide) (by decide)).mul ha
  · have hb : (b : ZMod p) = (a : ZMod p) := by
      have hab : (a : ZMod p) - (b : ZMod p) = 0 := by simpa [directions] using hi
      linear_combination -hab
    constructor
    · intro h
      simpa [directions] using h 0 (by decide)
    · intro h l hl
      have ha : IsSquare (a : ZMod p) := by simpa using h
      fin_cases l
      · simpa [directions] using ha
      · simpa [directions, hb] using ha
      · simpa [directions, hb, two_mul] using (h2 (by decide) (by decide)).mul ha
      · exact (hl rfl).elim

/-- The two integer cells for each of the four offsets are positive squares. -/
theorem integer_grid_pair {e : ℕ} {a b : ℤ}
    (hs : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) (i : Fin 4) :
    PositiveSquare ((e : ℤ)^2 + directions a b i) ∧
      PositiveSquare ((e : ℤ)^2 - directions a b i) := by
  fin_cases i <;> constructor
  · simpa [grid, directions] using hs 0 0
  · simpa [grid, directions] using hs 2 2
  · simpa [grid, directions] using hs 0 2
  · simpa [grid, directions] using hs 2 0
  · convert hs 2 1 using 1; simp [grid, directions]; ring
  · convert hs 0 1 using 1; simp [grid, directions]; ring
  · convert hs 1 2 using 1; simp [grid, directions]; ring
  · convert hs 1 0 using 1; simp [grid, directions]; ring

private theorem integer_grid_local {e : ℕ} {a b : ℤ}
    (hs : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    PadicGridSquare p e a b := by
  intro i j
  obtain ⟨_, n, hn⟩ := hs i j
  rw [hn, Int.cast_pow, Int.cast_natCast]
  exact IsSquare.sq (n : ℤ_[p])

private theorem displacement_nonzero {m a b : ℤ} (h : (grid m a b).Injective2)
    (i : Fin 4) : directions a b i ≠ 0 := by
  intro z
  fin_cases i <;> simp [directions] at z
  · have eq : grid m a b 0 0 = grid m a b 1 1 := by simp [grid, z]
    exact (by decide : (0 : Fin 3) ≠ 1) (h eq).1
  · have eq : grid m a b 0 2 = grid m a b 1 1 := by simp [grid, z]
    exact (by decide : (0 : Fin 3) ≠ 1) (h eq).1
  · have eq : grid m a b 2 1 = grid m a b 1 1 := by simp [grid]; omega
    exact (by decide : (2 : Fin 3) ≠ 1) (h eq).1
  · have eq : grid m a b 1 2 = grid m a b 1 1 := by simp [grid]; omega
    exact (by decide : (2 : Fin 3) ≠ 1) (h eq).2

/-- Every primitive positive square grid has one exceptional displacement
at a center prime 5, 13 or 17. Its exact positive valuation obeys the
listed restrictions, with the two cancellations at 17 tested separately. -/
theorem primitive_small_prime_depth
    {e : ℕ} {a b : ℤ} (small : p = 5 ∨ p = 13 ∨ p = 17)
    (he : 0 < e) (hpe : p ∣ e)
    (hinj : (grid ((e : ℤ)^2) a b).Injective2)
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hs : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    ∃ i : Fin 4, (p : ℤ) ∣ directions a b i ∧
      (∀ l ≠ i, ¬ (p : ℤ) ∣ directions a b l) ∧
      (p ≠ 17 → i = 0 ∨ i = 1) ∧
      let k := padicValNat p e
      let j := padicValInt p (directions a b i)
      0 < j ∧ ∃ (E : ℤ_[p]ˣ) (u : ℤ_[p]), red u ≠ 0 ∧
        (e : ℤ_[p]) = (E : ℤ_[p]) * (p : ℤ_[p])^k ∧
        (directions a b i : ℤ_[p]) = (E : ℤ_[p])^2 * ((p : ℤ_[p])^j*u) ∧
        (∀ l ≠ i, IsSquare (directions a b l : ZMod p)) ∧
        ((j < 2*k ∧ Even j ∧ IsSquare (red u)) ∨
          (j = 2*k ∧ 1+u ≠ 0 ∧ 1-u ≠ 0 ∧ p ≠ 5 ∧
            (p = 13 → red u = 2 ∨ red u = -2) ∧
            (p = 17 → (red u = 3 ∨ red u = -3) ∨
              (red u = 1 ∧ VanishingSquare (1-u)) ∨
              (red u = -1 ∧ VanishingSquare (1+u)))) ∨ 2*k < j) := by
  have hodd : p ≠ 2 := by rcases small with h | h | h <;> omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    apply Ring.two_ne_zero
    rwa [ZMod.ringChar_zmod_n]
  have h4 : p % 4 = 1 := by rcases small with h | h | h <;> omega
  have hn : IsSquare (-1 : ZMod p) :=
    FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card, h4]; decide)
  have hchoose : ∃ i : Fin 4, (p : ℤ) ∣ directions a b i ∧ (p ≠ 17 → i = 0 ∨ i = 1) := by
    by_cases h : p = 17
    · rcases seventeen_direction (h ▸ hpe) hs with ha | hb | hab | hba
      · exact ⟨0, by simpa [directions, h] using ha, fun hn => (hn h).elim⟩
      · exact ⟨1, by simpa [directions, h] using hb, fun hn => (hn h).elim⟩
      · exact ⟨2, by simpa [directions, h] using hab, fun hn => (hn h).elim⟩
      · exact ⟨3, by simpa [directions, h] using hba, fun hn => (hn h).elim⟩
    · have hsmall : p = 5 ∨ p = 13 := by tauto
      rcases small_center_corner hsmall hpe hs with ha | hb
      · exact ⟨0, by simpa [directions] using ha, fun _ => Or.inl rfl⟩
      · exact ⟨1, by simpa [directions] using hb, fun _ => Or.inr rfl⟩
  obtain ⟨i, hi, hshape⟩ := hchoose
  have hp : p.Prime := Fact.out
  have others (l : Fin 4) (hl : l ≠ i) : ¬ (p : ℤ) ∣ directions a b l := fun hd =>
    MagicSquares.Witness.no_two_directions hp hodd hl
      (primitive_center_prime_not_dvd_both_offsets hprim hp hpe) ⟨hd, hi⟩
  have hi0 := displacement_nonzero hinj i
  have hj : 0 < padicValInt p (directions a b i) := by
    have h := (padicValInt_dvd_iff (p := p) 1 (directions a b i)).mp (by simpa using hi)
    exact (h.resolve_left hi0)
  have hunit (l : Fin 4) (hl : l ≠ i) : (directions a b l : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (others l hl)
  obtain ⟨E, u, hu, heq, hdq, htest⟩ :=
    grid_exception_iff h2 hn he.ne' hpe hi0 hunit
  obtain ⟨hrest, hdepth⟩ := htest.mp (integer_grid_local hs)
  refine ⟨i, hi, others, hshape, hj, E, u, hu, heq, hdq, hrest, ?_⟩
  rcases hdepth with low | ⟨eq, crit⟩ | high
  · exact Or.inl low
  · have hpos := integer_grid_pair hs i
    have pn : (e : ℤ_[p])^2 + (directions a b i : ℤ_[p]) ≠ 0 := by
      exact_mod_cast hpos.1.1.ne'
    have mn : (e : ℤ_[p])^2 - (directions a b i : ℤ_[p]) ≠ 0 := by
      exact_mod_cast hpos.2.1.ne'
    have hcenter : (e : ℤ_[p])^2 = (E : ℤ_[p])^2 * (p : ℤ_[p])^(2*padicValNat p e) := by
      rw [heq, mul_pow, ← pow_mul, Nat.mul_comm (padicValNat p e) 2]
    have off : (directions a b i : ℤ_[p]) = (e : ℤ_[p])^2 * u := by
      rw [hdq, hcenter, eq, mul_assoc]
    have plus : 1+u ≠ 0 := by
      intro hz
      apply pn
      rw [off, show (e : ℤ_[p])^2 + (e : ℤ_[p])^2*u = (e : ℤ_[p])^2*(1+u) by ring, hz, mul_zero]
    have minus : 1-u ≠ 0 := by
      intro hz
      apply mn
      rw [off, show (e : ℤ_[p])^2 - (e : ℤ_[p])^2*u = (e : ℤ_[p])^2*(1-u) by ring, hz, mul_zero]
    refine Or.inr (Or.inl ⟨eq, plus, minus, ?_, ?_, ?_⟩)
    · rintro rfl
      exact critical5 hu crit
    · rintro rfl
      exact (critical13 hu).mp crit
    · rintro rfl
      exact (critical17 hu).mp crit
  · exact Or.inr (Or.inr high)

/-- If 5 occurs just once in the center root, it divides one corner offset
to order at least three. -/
theorem five_single_power_corner {e : ℕ} {a b : ℤ} (he : 0 < e) (hpe : 5 ∣ e)
    (hk : padicValNat 5 e = 1)
    (hinj : (grid ((e : ℤ)^2) a b).Injective2)
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hs : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ (5 : ℤ)^3 ∣ directions a b i := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨i, _, _, hshape, hj, E, u, hu, heq, hdq, hrest, hdepth⟩ :=
    primitive_small_prime_depth (p := 5) (Or.inl rfl) he hpe hinj hprim hs
  refine ⟨i, hshape (by decide), (padicValInt_dvd_iff (p := 5) 3 _).mpr (Or.inr ?_)⟩
  rcases hdepth with ⟨h, r, _⟩ | ⟨h, _, _, hbad, _⟩ | h
  · obtain ⟨t, ht⟩ := r
    rw [hk] at h
    omega
  · exact (hbad rfl).elim
  · exact Nat.succ_le_of_lt (by simpa only [hk, Nat.mul_one] using h)

end MagicSquareCenter.PrimeSlopes
