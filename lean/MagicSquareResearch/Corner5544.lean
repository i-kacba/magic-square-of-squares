
import MagicSquareResearch.CommonAbscissa
import MagicSquareResearch.Descent195Classes

/-! Local 2-isogeny descent certificates for the reciprocal quotient at 5544/7225. -/

namespace MagicSquareCorner5544

open MagicSquareDescent195

def a : ℤ := -60256208625459
def b : ℤ := 126336871818126592028656250
def a' : ℤ := 120512417250918
def b' : ℤ := 3125463190642333222028335681

theorem dual_parameters : a' = -2 * a ∧ b' = a ^ 2 - 4 * b := by norm_num [a, b, a', b']

theorem shifted_model {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - 1083933354153486604685663977 * x - 13668316415841237939463772212052059256904) :
    let z := x + 20085402875153
    y ^ 2 = z ^ 3 + (a : ℚ) * z ^ 2 + (b : ℚ) * z := by
  dsimp [a, b]
  norm_num
  linear_combination h

theorem shifted_factorization (z : ℚ) :
    z ^ 3 + (a : ℚ) * z ^ 2 + (b : ℚ) * z =
      z * (z - 2175183219209) * (z - 58081025406250) := by
  norm_num [a, b]
  ring

private theorem shifted_nonneg {z y : ℚ}
    (h : y ^ 2 = z ^ 3 + (a : ℚ) * z ^ 2 + (b : ℚ) * z) : 0 ≤ z := by
  by_contra! hz
  rw [shifted_factorization] at h
  have neg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hz (by linarith : z - 2175183219209 < 0))
    (by linarith : z - 58081025406250 < 0)
  rw [← h] at neg
  exact (not_lt_of_ge (sq_nonneg _)) neg

private theorem chart_of_unit {R : Type*} [CommRing R] {d f e r s n : R}
    (hu : IsUnit s) (eq : n ^ 2 = d * r ^ 4 + f * r ^ 2 * s ^ 2 + e * s ^ 4) :
    ∃ x v : R, v ^ 2 = d * x ^ 4 + f * x ^ 2 + e := by
  obtain ⟨u, rfl⟩ := hu
  let t : R := ↑u⁻¹
  have ht : (u : R) * t = 1 := Units.mul_inv u
  refine ⟨r * t, n * t ^ 2, ?_⟩
  calc
    _ = n ^ 2 * t ^ 4 := by ring
    _ = d * (r * t) ^ 4 + f * (r * t) ^ 2 * ((u : R) * t) ^ 2 + e * ((u : R) * t) ^ 4 := by rw [eq]; ring
    _ = _ := by simp [ht]

private theorem int_unit_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ)
    {r : ℤ} (h : ¬(p : ℤ) ∣ r) : IsUnit (r : ZMod (p ^ k)) := by
  have nd : ¬p ∣ r.natAbs := by
    intro hd
    exact h (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
  have cp := ((hp.coprime_iff_not_dvd.mpr nd).symm).pow_right k
  have u := (ZMod.isUnit_iff_coprime _ _).mpr cp
  by_cases hr : 0 ≤ r
  · have eq := Int.natAbs_of_nonneg hr
    have e : (r.natAbs : ZMod (p ^ k)) = r := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod (p ^ k))) eq
    rwa [e] at u
  · have eq : ((r.natAbs : ℕ) : ℤ) = -r := by omega
    have e : (r.natAbs : ZMod (p ^ k)) = -(r : ZMod (p ^ k)) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ZMod (p ^ k))) eq
    rw [e] at u
    simpa only [neg_neg] using u.neg

private theorem quartic_charts {p : ℕ} (hp : p.Prime) (k : ℕ) {d f e : ℤ}
    (h : Quartic d f e) :
    (∃ x v : ZMod (p ^ k), v ^ 2 = (d : ZMod (p ^ k)) * x ^ 4 + (f : ZMod (p ^ k)) * x ^ 2 + e) ∨
    (∃ x v : ZMod (p ^ k), v ^ 2 = (e : ZMod (p ^ k)) * x ^ 4 + (f : ZMod (p ^ k)) * x ^ 2 + d) := by
  obtain ⟨r, s, n, cp, eq⟩ := h
  have eq' : (n : ZMod (p ^ k)) ^ 2 =
      (d : ZMod (p ^ k)) * (r : ZMod (p ^ k)) ^ 4 +
      (f : ZMod (p ^ k)) * (r : ZMod (p ^ k)) ^ 2 * (s : ZMod (p ^ k)) ^ 2 +
      (e : ZMod (p ^ k)) * (s : ZMod (p ^ k)) ^ 4 := by
    have h := congrArg (fun t : ℤ => (t : ZMod (p ^ k))) eq
    change ((n ^ 2 : ℤ) : ZMod (p ^ k)) = ((d * r ^ 4 + f * r ^ 2 * s ^ 2 + e * s ^ 4 : ℤ) : ZMod (p ^ k)) at h
    push_cast at h
    exact h
  by_cases hs : (p : ℤ) ∣ s
  · have hr : ¬(p : ℤ) ∣ r := by
      intro hr
      have u := cp.isUnit_of_dvd' hr hs
      have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (isUnit_iff_dvd_one.mp u)
      have := hp.two_le
      omega
    refine Or.inr (chart_of_unit (r := (s : ZMod (p ^ k))) (n := (n : ZMod (p ^ k)))
      (int_unit_prime_power hp k hr) ?_)
    linear_combination eq'
  · exact Or.inl (chart_of_unit (int_unit_prime_power hp k hs) eq')

private def squareBits (m mask : ℕ) : Prop :=
  ∀ n : Fin m, mask.testBit (n.val ^ 2 % m) = true

private def chart (m mask : ℕ) (d f e : ℤ) : Bool :=
  (List.range m).any fun x =>
    mask.testBit ((d * (x : ℤ) ^ 4 + f * (x : ℤ) ^ 2 + e) % (m : ℤ)).toNat

private def localTest (m mask : ℕ) (d f e : ℤ) : Bool :=
  chart m mask d f e || chart m mask e f d

private theorem chart_true {m mask : ℕ} [NeZero m] (hs : squareBits m mask)
    {d f e : ℤ} {x v : ZMod m}
    (h : v ^ 2 = (d : ZMod m) * x ^ 4 + (f : ZMod m) * x ^ 2 + e) :
    chart m mask d f e = true := by
  apply List.any_eq_true.mpr
  refine ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), ?_⟩
  let n : ℤ := d * (x.val : ℤ) ^ 4 + f * (x.val : ℤ) ^ 2 + e
  have eq : (n : ZMod m) = v ^ 2 := by
    dsimp [n]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h.symm
  have hv : (v ^ 2).val = v.val ^ 2 % m := by
    have hv' : (v ^ 2 : ZMod m) = ((v.val ^ 2 : ℕ) : ZMod m) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [hv', ZMod.val_natCast]
  change mask.testBit (n % (m : ℤ)).toNat = true
  rw [← ZMod.val_intCast n, Int.toNat_natCast, eq, hv]
  exact hs ⟨v.val, ZMod.val_lt v⟩

private theorem local_true {p k mask : ℕ} (hp : p.Prime) (hs : squareBits (p ^ k) mask)
    {d f e : ℤ} (h : Quartic d f e) : localTest (p ^ k) mask d f e = true := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases quartic_charts hp k h with ⟨x, v, eq⟩ | ⟨x, v, eq⟩
  · simp [localTest, chart_true hs eq]
  · simp [localTest, chart_true hs eq]

private def divisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisors ps ++ (divisors ps).map (p * ·)

private theorem list_dvd_mem : ∀ (ps : List ℕ), (∀ p ∈ ps, Nat.Prime p) →
    ∀ d : ℕ, d ∣ ps.prod → d ∈ divisors ps
  | [], _, d, h => by simpa [divisors] using Nat.dvd_one.mp h
  | p :: ps, hp, d, h => by
    have pp := hp p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    change d ∣ p * ps.prod at h
    simp only [divisors, List.mem_append, List.mem_map]
    by_cases hd : p ∣ d
    · obtain ⟨r, rfl⟩ := hd
      exact Or.inr ⟨r, list_dvd_mem ps hps r (Nat.dvd_of_mul_dvd_mul_left pp.pos h), rfl⟩
    · exact Or.inl (list_dvd_mem ps hps d ((pp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h))

private def primesE : List ℕ := [2, 5, 7, 11, 13, 17, 41, 769]
private def primesIso : List ℕ := [7, 11, 61, 73, 113]

private theorem divisor_list {d b : ℤ} {ps : List ℕ} {k : ℕ} (hk : k ≠ 0)
    (hs : Squarefree d) (hd : d ∣ b) (hb : b ∣ ((ps.prod : ℕ) : ℤ) ^ k)
    (hp : ∀ p ∈ ps.toFinset, Nat.Prime p) : d.natAbs ∈ divisors ps := by
  have hh := (hs.dvd_pow_iff_dvd hk).mp (hd.trans hb)
  exact list_dvd_mem ps (by simpa using hp) _ (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh)

private theorem mask4 : squareBits 4 3 := by unfold squareBits; decide +kernel
private theorem mask343 : squareBits 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 := by unfold squareBits; decide +kernel
private theorem mask73 : squareBits 73 9059857384996697084767 := by unfold squareBits; decide +kernel
private theorem mask113 : squareBits 113 8586949319576899938239170417650583 := by unfold squareBits; decide +kernel
private theorem mask32 : squareBits 32 33751571 := by unfold squareBits; decide +kernel
private theorem mask5 : squareBits 5 19 := by unfold squareBits; decide +kernel
private theorem mask121 : squareBits 121 740263759254911624382188592437514811 := by unfold squareBits; decide +kernel
private theorem mask169 : squareBits 169 516886613011517927009227417550539545172651979003419 := by unfold squareBits; decide +kernel
private theorem mask41 : squareBits 41 1870503675703 := by unfold squareBits; decide +kernel

def survivors : List ℕ := [1, 2, 77, 85, 154, 170, 6545, 9997, 13090, 19994, 769769, 849745, 1539538, 1699490, 65430365, 130860730]

private def testE (d : ℤ) : Bool :=
  localTest 4 3 d a (b / d) &&
  localTest 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 d a (b / d) &&
  localTest 73 9059857384996697084767 d a (b / d) &&
  localTest 113 8586949319576899938239170417650583 d a (b / d)

private def testIso (d : ℤ) : Bool :=
  localTest 32 33751571 d a' (b' / d) &&
  localTest 5 19 d a' (b' / d) &&
  localTest 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 d a' (b' / d) &&
  localTest 121 740263759254911624382188592437514811 d a' (b' / d) &&
  localTest 169 516886613011517927009227417550539545172651979003419 d a' (b' / d) &&
  localTest 41 1870503675703 d a' (b' / d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkE :
    ((divisors primesE).all fun d => !testE (d : ℤ) || survivors.contains d) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkIso :
    ((divisors primesIso).all fun d => (!testIso (d : ℤ) || d == 1) && !testIso (-(d : ℤ))) = true := by
  decide +kernel

theorem original_classes {d : ℤ} (pos : 0 < d) (hs : Squarefree d) (hd : d ∣ b)
    (hq : Quartic d a (b / d)) : d.natAbs ∈ survivors := by
  have mem := divisor_list (k := 6) (ps := primesE) (by decide) hs hd (by decide)
    (by decide +kernel : ∀ p ∈ primesE.toFinset, Nat.Prime p)
  have he : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg pos.le
  have yes : testE d = true := by
    have q4 : localTest 4 3 d a (b / d) = true :=
      local_true (p := 2) (k := 2) (by decide) mask4 hq
    have q343 : localTest 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 d a (b / d) = true :=
      local_true (p := 7) (k := 3) (by decide) mask343 hq
    have q73 : localTest 73 9059857384996697084767 d a (b / d) = true :=
      local_true (p := 73) (k := 1) (by decide) mask73 hq
    have q113 : localTest 113 8586949319576899938239170417650583 d a (b / d) = true :=
      local_true (p := 113) (k := 1) (by decide) mask113 hq
    simp [testE, q4, q343, q73, q113]
  have done := List.all_eq_true.mp checkE _ mem
  rw [he, yes] at done
  simpa using done

theorem isogenous_classes {d : ℤ} (hs : Squarefree d) (hd : d ∣ b')
    (hq : Quartic d a' (b' / d)) : d = 1 := by
  have mem := divisor_list (k := 8) (ps := primesIso) (by decide) hs hd (by decide)
    (by decide +kernel : ∀ p ∈ primesIso.toFinset, Nat.Prime p)
  have yes : testIso d = true := by
    have q32 : localTest 32 33751571 d a' (b' / d) = true :=
      local_true (p := 2) (k := 5) (by decide) mask32 hq
    have q5 : localTest 5 19 d a' (b' / d) = true :=
      local_true (p := 5) (k := 1) (by decide) mask5 hq
    have q343 : localTest 343 3103898225380264102819762530551544826373304096601331058646719636881507695479798350112339031172325935895 d a' (b' / d) = true :=
      local_true (p := 7) (k := 3) (by decide) mask343 hq
    have q121 : localTest 121 740263759254911624382188592437514811 d a' (b' / d) = true :=
      local_true (p := 11) (k := 2) (by decide) mask121 hq
    have q169 : localTest 169 516886613011517927009227417550539545172651979003419 d a' (b' / d) = true :=
      local_true (p := 13) (k := 2) (by decide) mask169 hq
    have q41 : localTest 41 1870503675703 d a' (b' / d) = true :=
      local_true (p := 41) (k := 1) (by decide) mask41 hq
    simp [testIso, q32, q5, q343, q121, q169, q41]
  have done := List.all_eq_true.mp checkIso _ mem
  by_cases hp : 0 ≤ d
  · have eq := Int.natAbs_of_nonneg hp
    rw [eq, yes] at done
    have hnat : d.natAbs = 1 := by
      by_contra h
      simp [h] at done
    omega
  · have eq : -(d.natAbs : ℤ) = d := by omega
    rw [eq, yes] at done
    simp at done

theorem rational_shifted_class {z y : ℚ} (hz : z ≠ 0)
    (h : y ^ 2 = z ^ 3 + (a : ℚ) * z ^ 2 + (b : ℚ) * z) :
    ∃ d ∈ survivors, ∃ q : ℚ, z = (d : ℚ) * q ^ 2 := by
  have zp := lt_of_le_of_ne (shifted_nonneg h) (Ne.symm hz)
  obtain ⟨d, hs, hd, hq, q, e⟩ := quartic_of_point hz h
  have pos : 0 < d := by
    have hp : 0 < (d : ℚ) := by
      by_contra! hd
      rw [e] at zp
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _))) zp
    exact_mod_cast hp
  refine ⟨d.natAbs, original_classes pos hs hd hq, q, ?_⟩
  have eq : (d.natAbs : ℚ) = (d : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℚ)) (Int.natAbs_of_nonneg pos.le)
  rw [eq]
  exact e

#print axioms shifted_model
#print axioms original_classes
#print axioms isogenous_classes
#print axioms rational_shifted_class

end MagicSquareCorner5544
