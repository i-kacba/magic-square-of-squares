import MagicSquareResearch.EdgePoleNumeratorPrimes
import MagicSquareResearch.EdgeDenominatorTestsBranch

/-! The four upper-cover factors at the three finite poles of the recovered tests. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

/-- The order is the vanishing coordinate R, S, U, respectively. -/
def finitePole {K : Type*} [Ring K] (j : Fin 3) : K := ![0,-51,-4851] j

def finitePoleClass {K : Type*} [Ring K] (j : Fin 3) (i : Fin 4) : K :=
  (![![15,42,2,-35], ![165,14,66,-35], ![85,-714,-6,-35]] j) i

private def finitePoleScale (j : Fin 3) (i : Fin 4) : ℕ :=
  (![![561,119,33,7], ![170,204,4,10], ![330,28,132,70]] j) i

private theorem pole_class_identity {K : Type} [CommRing K] (j : Fin 3) (i : Fin 4) :
    (↑(upperCover i) : K) * factors (R := K) (finitePole (K := K) j) 1 i =
      finitePoleClass (K := K) j i * (↑(finitePoleScale j i) : K)^2 := by
  fin_cases j <;> fin_cases i <;>
    norm_num [finitePole,finitePoleClass,finitePoleScale,upperCover,factors]

private theorem pole_unit {p n : ℕ} [Fact p.Prime] (h : (39270 : ZMod p) ≠ 0) (hn : n ∣ 39270^2) :
    (n : ZMod p) ≠ 0 := by
  intro e
  have dv := ((ZMod.natCast_eq_zero_iff n p).mp e).trans hn
  have hz := (ZMod.natCast_eq_zero_iff (39270^2) p).mpr dv
  exact pow_ne_zero 2 h (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)

private theorem cancel_square {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    IsSquare (a*b^2) ↔ IsSquare a := by
  constructor
  · intro h
    have d := h.div (IsSquare.sq b)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ hb)] at d
  · exact fun h => h.mul (IsSquare.sq _)

/-- The normalized table is valid at every prime away from 2, 3, 5, 7, 11, 17. -/
theorem finite_pole_factor_class_iff {p : ℕ} [Fact p.Prime] (hgood : (39270 : ZMod p) ≠ 0)
    (j : Fin 3) (i : Fin 4) :
    IsSquare ((upperCover i : ZMod p) * factors (finitePole j) 1 i) ↔
      IsSquare (finitePoleClass (K := ZMod p) j i) := by
  rw [pole_class_identity]
  exact cancel_square (pole_unit hgood (by fin_cases j <;> fin_cases i <;> decide))

/-- The four raw products are valid even at the coefficient primes. -/
theorem finite_pole_raw_factors {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (j : Fin 3)
    (hj : p ∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] j)) :
    ∀ i : Fin 4, IsSquare ((upperCover i : ZMod p) * factors (finitePole j) 1 i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D : ℤ := R.den
  let M : ℤ := 1309*R.num^4
  have d0 : (D : ℚ) ≠ 0 := by dsimp [D]; exact_mod_cast R.den_ne_zero
  have absD : ¬ p ∣ R.den := by
    obtain ⟨ds,du⟩ := coupled_common_denominator q
    have aux (x : ℚ) (dx : R.den=x.den) (hx : p ∣ x.num.natAbs) : ¬ p ∣ R.den :=
      fun dd => hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hx (dx ▸ dd))
    fin_cases j
    · exact aux R rfl hj
    · exact aux S ds hj
    · exact aux U du hj
  have dunit : (D : ZMod p) ≠ 0 := by
    dsimp [D]
    rw [Int.cast_natCast]
    exact fun e => absD ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have he : t*(D : ℚ)^4 = (M : ℚ) := by
    rw [ht, ← R.num_div_den]
    push_cast [D,M]
    field_simp [R.den_ne_zero]
  have hM : (M : ZMod p) = finitePole j * (D : ZMod p)^4 := by
    obtain ⟨e₁,e₂⟩ := coupled_integral_equations q
    change 77*R.num^4+3*D^4 = 5*S.num^4 at e₁
    change 17*R.num^4+63*D^4 = 5*U.num^4 at e₂
    have em₁ : M+51*D^4=85*S.num^4 := by dsimp [M]; linear_combination 17*e₁
    have em₂ : M+4851*D^4=385*U.num^4 := by dsimp [M]; linear_combination 77*e₂
    have zero_num (n : ℤ) (hn : p ∣ n.natAbs) : (n : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr (Int.natCast_dvd.mpr hn)
    fin_cases j
    · have r0 := zero_num R.num hj
      push_cast [M]
      simp [r0,finitePole]
    · have e := congrArg (fun z : ℤ => (z : ZMod p)) em₁
      push_cast at e
      rw [zero_num S.num hj] at e
      simp [finitePole]
      linear_combination e
    · have e := congrArg (fun z : ℤ => (z : ZMod p)) em₂
      push_cast at e
      rw [zero_num U.num hj] at e
      simp [finitePole]
      linear_combination e
  intro i
  obtain ⟨u,hu⟩ := h.2.2.2.2.1 i
  have eq : ((factors M (D^4) i : ℤ) : ℚ) =
      (upperCover i : ℚ)*u^2*(D : ℚ)^4 := by
    rw [← hu]
    fin_cases i <;> simp [factors] <;> rw [← he] <;> ring
  have sq : IsSquare ((upperCover i : ℤ)*factors M (D^4) i) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨(upperCover i : ℚ)*u*(D : ℚ)^2,?_⟩
    push_cast
    rw [eq]
    ring
  have redsq := sq.map (Int.castRingHom (ZMod p))
  change IsSquare (((upperCover i : ℤ)*factors M (D^4) i : ℤ) : ZMod p) at redsq
  have e : (((upperCover i : ℤ)*factors M (D^4) i : ℤ) : ZMod p) =
      ((upperCover i : ZMod p)*factors (finitePole j) 1 i) * ((D : ZMod p)^2)^2 := by
    fin_cases i <;> simp [factors] <;> rw [hM] <;> ring
  rw [e] at redsq
  exact (cancel_square (pow_ne_zero _ dunit)).mp redsq

theorem finite_pole_good_of_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (hcoef : ¬ p ∣ 6545) : (39270 : ZMod p) ≠ 0 := by
  intro z
  have d : p ∣ 6*6545 := (ZMod.natCast_eq_zero_iff 39270 p).mp z
  have d6 := (hp.dvd_mul.mp d).resolve_right hcoef
  have : p ≤ 6 := Nat.le_of_dvd (by decide) d6
  have := hp.two_le
  omega

/-- Exact normalized square classes at every prime ≡ 1 mod 8 away from 6545. -/
theorem finite_pole_factor_classes {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (hcoef : ¬ p ∣ 6545) (j : Fin 3)
    (hj : p ∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] j)) :
    ∀ i : Fin 4, IsSquare (finitePoleClass (K := ZMod p) j i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact fun i => (finite_pole_factor_class_iff (finite_pole_good_of_mod_eight hp h8 hcoef) j i).mp
    (finite_pole_raw_factors h ht q hp j hj i)

#print axioms finite_pole_raw_factors
#print axioms finite_pole_factor_classes
#print axioms finite_pole_factor_class_iff

end MagicSquares.Witness.EdgeSieve
