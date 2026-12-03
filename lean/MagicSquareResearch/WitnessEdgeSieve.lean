import MagicSquareResearch.WitnessSmoothEdgeDescent

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

abbrev Tuple := Fin 4 → ℕ

def primes : List ℕ := [2,3,5,7,11,13,17,37]

private def maskOf (k : ℕ) (i : Fin 4) : Bool := k.testBit i.val
private def allMasks : List (Fin 4 → Bool) := (List.range 16).map maskOf

private theorem allMasks_complete : ∀ mask : Fin 4 → Bool, mask ∈ allMasks := by decide +kernel

private def choices (p : ℕ) : List (Fin 4 → Bool) := allMasks.filter (fun b => decide (Feasible p b))

def tuples : List ℕ → List Tuple
  | [] => [fun _ => 1]
  | p::ps => (choices p).flatMap fun b => (tuples ps).map fun d i => (if b i then p else 1)*d i

private theorem tuple_in_list (bits : ℕ → Fin 4 → Bool) (ps : List ℕ)
    (h : ∀ p ∈ ps, Feasible p (bits p)) :
    (fun i => (ps.map (fun p => if bits p i then p else 1)).prod) ∈ tuples ps := by
  induction ps with
  | nil => simp [tuples]
  | cons p ps ih =>
    refine List.mem_flatMap.mpr ⟨bits p, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨allMasks_complete _, by simpa using h p (by simp)⟩
    · exact List.mem_map.mpr ⟨_, ih (fun q hq => h q (by simp [hq])), rfl⟩

theorem tuple_from_factorization {d : Tuple} {bits : ℕ → Fin 4 → Bool}
    (hd : ∀ i, d i ≠ 0) (hfactor : ∀ p i, (d i).factorization p = if bits p i then 1 else 0)
    (hpr : ∀ p i, bits p i = true → p ∈ badPrimes)
    (hmask : ∀ p, bits p ∈ masks p) : d ∈ tuples primes := by
  have ht := tuple_in_list bits primes (fun p _ => (Finset.mem_filter.mp (hmask p)).2)
  have hlist : ∀ p, p ∈ primes ↔ p ∈ badPrimes := by intro p; simp [primes, badPrimes]
  have he (i : Fin 4) : d i = (primes.map fun p => if bits p i then p else 1).prod := by
    have hsub : (d i).factorization.support ⊆ primes.toFinset := by
      intro p hp
      have hz := Finsupp.mem_support_iff.mp hp
      rw [hfactor] at hz
      apply List.mem_toFinset.mpr
      exact (hlist p).mpr (hpr p i (by cases hh : bits p i <;> simp_all))
    have hp (p : ℕ) : p^(d i).factorization p = if bits p i then p else 1 := by
      rw [hfactor]
      split <;> simp
    calc
      d i = ∏ p ∈ (d i).factorization.support, p^(d i).factorization p :=
        (Nat.prod_factorization_pow_eq_self (hd i)).symm
      _ = ∏ p ∈ primes.toFinset, p^(d i).factorization p :=
        by
          apply Finset.prod_subset hsub
          intro p _ hs
          rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
      _ = _ := by simp [hp, primes, Finset.prod_insert]
  have hf : d = fun i => (primes.map fun p => if bits p i then p else 1).prod := funext he
  rwa [← hf] at ht

def factors {R : Type} [CommRing R] (m n : R) : Fin 4 → R :=
  ![5049*n-m, m+2499*n, m+99*n, m-49*n]

def cubic {R : Type} [CommRing R] (m n : R) : R := n*m*(m+51*n)*(m+4851*n)

def testA {R : Type} [CommRing R] (m n y : R) : R := y*(50*y+(m^2-247401*n^2))
def testB {R : Type} [CommRing R] (m n y : R) : R := 2*y*(52*y+((m+51*n)^2+244800*n^2))
def testC {R : Type} [CommRing R] (m n y : R) : R := 2*y*(148*y+((m+4851*n)^2-23284800*n^2))

def Residual {R : Type} [CommRing R] (m n y : R) : Prop :=
  y^2 = cubic m n ∧ IsSquare (testA m n y) ∧ IsSquare (testB m n y) ∧ IsSquare (testC m n y)

private theorem cube_int {s : ℚ} {w : ℤ} (h : s^2 = (w : ℚ)) : ∃ z : ℤ, s = z := by
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp ⟨s, by simpa [pow_two] using h.symm⟩
  have he : (w : ℚ) = (z : ℚ)*(z : ℚ) := by exact_mod_cast hz
  have hh : (s-(z : ℚ))*(s+(z : ℚ)) = 0 := by linear_combination h+he
  rcases mul_eq_zero.mp hh with ha | hb
  · exact ⟨z, by linarith⟩
  · exact ⟨-z, by push_cast; linarith⟩

private theorem unabs_square {u r z : ℚ} (hz : z ≠ 0) (he : (u+r)*(u-r) = z^2)
    (hs : IsSquare (u+|r|)) : IsSquare (u+r) := by
  by_cases hr : 0 ≤ r
  · simpa only [abs_of_nonneg hr] using hs
  · rw [abs_of_neg (lt_of_not_ge hr), ← sub_eq_add_neg] at hs
    obtain ⟨s, hsq⟩ := hs
    have hn : s ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsq
      rw [hsq, mul_zero] at he
      exact (pow_ne_zero 2 hz) he.symm
    refine ⟨z/s, ?_⟩
    field_simp
    linear_combination he - (u+r)*hsq

theorem lifted_ordinates {v t y : ℚ} (hl : -25<v) (hu : v<25) (hv : v ≠ 0)
    (hs : SixSquares v) (ht : 49<t) (he : y^2=t*(t+51)*(t+4851))
    (hf : quartic t=(2*y*v)^2) :
    ∃ z : ℤ, Residual t.num (t.den : ℤ) z := by
  have hn : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have hm : (t.num : ℚ) = (t.den : ℚ)*t := by
    rw [mul_comm]
    exact (div_eq_iff (ne_of_gt hn)).mp (Rat.num_div_den t)
  have hy : y ≠ 0 := by
    intro hz
    rw [hz] at he
    have ht₀ : 0<t := by linarith
    have hp : 0 < t*(t+51)*(t+4851) := by positivity
    exact hp.ne' (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.symm)
  let w := (t.den : ℚ)^2*y
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hweq : w^2 = (cubic t.num (t.den : ℤ) : ℤ) := by
    unfold cubic
    push_cast
    rw [hm]
    dsimp [w]
    linear_combination (t.den : ℚ)^4*he
  obtain ⟨z, hz⟩ := cube_int hweq
  let a := (t^2-247401)/(2*y)
  let b := ((t+51)^2+244800)/(2*y)
  let c := ((t+4851)^2-23284800)/(2*y)
  obtain ⟨ea, eb, ec⟩ := reconstructed_pairs hy he hf
  change |a|^2=625-v^2 at ea
  change |b|^2=676-v^2 at eb
  change |c|^2=5476-v^2 at ec
  rw [sq_abs] at ea eb ec
  obtain ⟨sa, sb, sc⟩ := (cover_lift_tests hl hu hy he hf).mp hs
  change IsSquare (50+2*|a|) at sa
  change IsSquare (26+|b|) at sb
  change IsSquare (74+|c|) at sc
  have sa' : IsSquare (50+2*a) := unabs_square (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hv)
    (by linear_combination -4*ea) (by rwa [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℚ))])
  have sb' : IsSquare (26+b) := unabs_square hv (by linear_combination -eb) sb
  have sc' : IsSquare (74+c) := unabs_square hv (by linear_combination -ec) sc
  have eA : testA (t.num : ℚ) (t.den : ℚ) w = w^2*(50+2*a) := by
    unfold testA a
    rw [hm]
    dsimp [w]
    field_simp
  have eB : testB (t.num : ℚ) (t.den : ℚ) w = (2*w)^2*(26+b) := by
    unfold testB b
    rw [hm]
    dsimp [w]
    field_simp; ring
  have eC : testC (t.num : ℚ) (t.den : ℚ) w = (2*w)^2*(74+c) := by
    unfold testC c
    rw [hm]
    dsimp [w]
    field_simp; ring
  obtain ⟨ra, ha⟩ := sa'
  obtain ⟨rb, hb⟩ := sb'
  obtain ⟨rc, hc⟩ := sc'
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [hz] at hweq
    exact_mod_cast hweq
  · apply Rat.isSquare_intCast_iff.mp
    simp only [testA, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [← hz, ← testA, eA]
    exact ⟨w*ra, by rw [ha]; ring⟩
  · apply Rat.isSquare_intCast_iff.mp
    simp only [testB, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [← hz, ← testB, eB]
    exact ⟨2*w*rb, by rw [hb]; ring⟩
  · apply Rat.isSquare_intCast_iff.mp
    simp only [testC, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [← hz, ← testC, eC]
    exact ⟨2*w*rc, by rw [hc]; ring⟩

theorem integral_sieve_model {v : ℚ} (hl : -25<v) (hu : v<25) (hv : v ≠ 0) (hs : SixSquares v) :
    ∃ (d k : Tuple) (m y : ℤ) (n : ℕ), d ∈ tuples primes ∧ m.natAbs.Coprime n ∧
      (∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2) ∧ Residual m (n : ℤ) y := by
  obtain ⟨t, y, d, k, ht, ht', he, hv', hd, hm, hf, hp⟩ := lift_to_squareclass_covers hl hu hv hs
  obtain ⟨hnz, _⟩ := clear_denominator ht ht' ⟨2*y*v, by simpa [pow_two] using hv'⟩
  have cold (i) : d i ≠ 0 := by intro h; exact hnz i (by rw [hd, h, zero_mul])
  obtain ⟨z, hz⟩ := lifted_ordinates hl hu hv hs ht he hv'
  have hden : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have hnum : (t.num : ℚ) = (t.den : ℚ)*t := by
    rw [mul_comm]
    exact (div_eq_iff (ne_of_gt hden)).mp (Rat.num_div_den t)
  have hbound (r : ℤ) (hr : (r : ℚ)<t) : r*(t.den : ℤ)<t.num := by
    exact_mod_cast (show (r : ℚ)*(t.den : ℚ)<(t.num : ℚ) by
      rw [hnum, mul_comm (t.den : ℚ)]; exact mul_lt_mul_of_pos_right hr hden)
  have hub : t.num < 5049*(t.den : ℤ) := by
    exact_mod_cast (show (t.num : ℚ)<5049*(t.den : ℚ) by
      rw [hnum, mul_comm (t.den : ℚ)]; exact mul_lt_mul_of_pos_right ht' hden)
  refine ⟨d,k,t.num,z,t.den,tuple_from_factorization cold hf hp hm,t.reduced,?_,hz⟩
  intro i
  have hmatch : factors t.num (t.den : ℤ) i = (integralFactor t.num t.den i : ℤ) := by
    fin_cases i <;> simp [factors, integralFactor, branch]
    · rw [abs_of_neg (sub_neg.mpr hub)]; ring
    · have h := hbound (-2499) (by norm_num; linarith)
      exact (abs_of_pos (by linarith only [h] : 0<t.num+2499*(t.den : ℤ))).symm
    · have h := hbound (-99) (by norm_num; linarith)
      exact (abs_of_pos (by linarith only [h] : 0<t.num+99*(t.den : ℤ))).symm
    · exact (abs_of_pos (sub_pos.mpr (hbound 49 (by exact_mod_cast ht)))).symm
  rw [hmatch, hd]
  push_cast
  rfl

#print axioms integral_sieve_model

end MagicSquares.Witness.EdgeSieve
