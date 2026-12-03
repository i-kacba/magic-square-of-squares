import MagicSquareResearch.EFEProjectiveBridge

/-! Fixed-prime certificates for B and D, including every Gaussian generator of the listed norms. -/

namespace ThreePrimeResidual.EFEProjective

def listedPrime : Fin 8 → ℕ := ![17, 41, 73, 89, 97, 113, 137, 193]

private def generatorRe : Fin 8 → ℕ := ![1, 5, 3, 5, 9, 7, 11, 7]
private def generatorIm : Fin 8 → ℕ := ![4, 4, 8, 8, 4, 8, 4, 12]

def listedGenerator (i : Fin 8) : G := ⟨generatorRe i, generatorIm i⟩

@[simp] private theorem reduce_generator (l : ℕ) (i : Fin 8) :
    reduce l (listedGenerator i) = ⟨(generatorRe i : ZMod l), (generatorIm i : ZMod l)⟩ := by
  ext <;> simp [listedGenerator]

private def signIndex (s t v : Bool) : Fin 8 :=
  ⟨(if s then 4 else 0) + (if t then 2 else 0) + (if v then 1 else 0),
    by cases s <;> cases t <;> cases v <;> decide⟩

private def auxiliariesB : Fin 8 → Fin 8 → ℕ :=
  ![![7, 7, 7, 7, 7, 7, 7, 7],
    ![7, 7, 7, 7, 7, 7, 7, 7],
    ![7, 7, 7, 7, 7, 7, 7, 7],
    ![7, 7, 7, 7, 7, 7, 7, 7],
    ![7, 7, 7, 7, 7, 7, 7, 7],
    ![19, 19, 11, 11, 11, 11, 23, 23],
    ![13, 13, 19, 19, 17, 17, 13, 13],
    ![11, 11, 37, 37, 29, 29, 11, 11]]

private def auxiliariesD : Fin 8 → Fin 8 → ℕ :=
  ![![19, 31, 19, 31, 31, 31, 31, 31],
    ![19, 29, 19, 29, 17, 17, 17, 17],
    ![19, 31, 19, 31, 17, 17, 17, 17],
    ![19, 29, 19, 29, 29, 31, 29, 31],
    ![19, 29, 19, 29, 17, 17, 17, 17],
    ![19, 29, 19, 29, 17, 17, 17, 17],
    ![19, 29, 19, 29, 29, 31, 29, 31],
    ![31, 29, 31, 29, 17, 17, 17, 17]]

private def auxiliary (d : Bool) (i : Fin 8) (s t v : Bool) : ℕ :=
  (if d then auxiliariesD else auxiliariesB) i (signIndex s t v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem auxiliary_test (d : Bool) (i : Fin 8) (s t v : Bool) :
    (auxiliary d i s t v).Prime ∧
      NoRoot d (reduce (auxiliary d i s t v) (listedGenerator i)) s t v := by
  constructor
  · fin_cases i <;> cases d <;> cases s <;> cases t <;> cases v <;> decide
  · generalize he : auxiliary d i s t v = l
    fin_cases i <;> cases d <;> cases s <;> cases t <;> cases v
    all_goals
      norm_num [auxiliary, auxiliariesB, auxiliariesD, signIndex] at he
      subst l
      norm_num [NoRoot, generatorRe, generatorIm]
      decide +kernel

private theorem canonical_certificate (d : Bool) (i : Fin 8) : Certificate d (listedGenerator i) :=
  fun s t v => ⟨auxiliary d i s t v, auxiliary_test d i s t v⟩

/-- All auxiliary primes used in the two finite certificate tables divide this modulus. -/
def auxiliaryModulus : ℕ := 7*11*13*17*19*23*29*31*37

private theorem auxiliary_dvd_modulus (d : Bool) (i : Fin 8) (s t v : Bool) :
    auxiliary d i s t v ∣ auxiliaryModulus := by
  fin_cases i <;> cases d <;> cases s <;> cases t <;> cases v <;> decide

/-- The projective obstruction also holds for any generator in the
coordinatewise congruence class of a listed generator. -/
theorem certificate_of_generator_congruence (d : Bool) (i : Fin 8) {a : G}
    (hre : (auxiliaryModulus : ℤ) ∣ a.re - (listedGenerator i).re)
    (him : (auxiliaryModulus : ℤ) ∣ a.im - (listedGenerator i).im) :
    Certificate d a := by
  intro s t v
  let l := auxiliary d i s t v
  have hd : (l : ℤ) ∣ (auxiliaryModulus : ℤ) := by
    exact_mod_cast auxiliary_dvd_modulus d i s t v
  have hr : (a.re : ZMod l) = ((listedGenerator i).re : ZMod l) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd.trans hre
  have hi : (a.im : ZMod l) = ((listedGenerator i).im : ZMod l) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd.trans him
  have e : reduce l a = reduce l (listedGenerator i) :=
    QuadraticAlgebra.ext (by simpa only [reduce_re] using hr) (by simpa only [reduce_im] using hi)
  have h := auxiliary_test d i s t v
  refine ⟨l, h.1, ?_⟩
  rw [e]
  exact h.2

private theorem certificate_neg {d : Bool} {a : G} (h : Certificate d a) :
    Certificate d (-a) := by
  intro s t v
  obtain ⟨l,hl,H⟩ := h s t v
  refine ⟨l,hl,fun C => ?_⟩
  simpa only [map_neg, show columns d (-(reduce l a)) (representative C) =
      columns d (reduce l a) (representative C) from funext (columns_neg d _ _)] using H C

private def rotateG (a : G) : G := ⟨-a.im, a.re⟩

@[simp] private theorem reduce_rotate (l : ℕ) (a : G) :
    reduce l (rotateG a) = rotate (reduce l a) := by
  ext <;> simp [rotateG, rotate]

private theorem certificate_rotate {d : Bool} {a : G} (h : Certificate d a) :
    Certificate d (rotateG a) := by
  intro s t v
  obtain ⟨l,hl,H⟩ := h s t v
  refine ⟨l,hl,fun C => ?_⟩
  simpa only [reduce_rotate, show columns d (rotate (reduce l a)) (representative C) =
      columns d (reduce l a) (representative C) from funext (columns_rotate d _ _)] using H C

private theorem representative_ne_zero {K : Type*} [Field K] (C : Option K) :
    representative C ≠ 0 := by
  cases C with
  | none =>
    intro h
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [representative] using congrArg QuadraticAlgebra.re h)
  | some t =>
    intro h
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [representative] using congrArg QuadraticAlgebra.im h)

private theorem certificate_star {d : Bool} {a : G} (h : Certificate d a) :
    Certificate d (star a) := by
  intro s t v
  obtain ⟨l,hl,H⟩ := h s t v
  let _ : Fact l.Prime := ⟨hl⟩
  refine ⟨l,hl,fun C => ?_⟩
  have hc : star (representative C : Quad (ZMod l)) ≠ 0 :=
    star_ne_zero.mpr (representative_ne_zero C)
  have he : columns d (star (reduce l a)) (representative C) =
      fun j => star (columns d (reduce l a) (star (representative C)) j) := by
    funext j
    simpa only [star_star] using columns_star d (reduce l a) (star (representative C)) j
  rw [reduce_star, he, determinant_star]
  exact neg_ne_zero.mpr (noRoot_of_primitive hc H)

private theorem certificate_unsigned_coords {d : Bool} {a b : G} (h : Certificate d b)
    (hre : a.re.natAbs = b.re.natAbs) (him : a.im.natAbs = b.im.natAbs) : Certificate d a := by
  rcases Int.natAbs_eq_natAbs_iff.mp hre with hx | hx <;>
    rcases Int.natAbs_eq_natAbs_iff.mp him with hy | hy
  · have eq : a = b := by ext <;> assumption
    rwa [eq]
  · have eq : a = star b := by ext <;> simp [hx, hy]
    exact eq ▸ certificate_star h
  · have eq : a = -star b := by ext <;> simp [hx, hy]
    exact eq ▸ certificate_neg (certificate_star h)
  · have eq : a = -b := by ext <;> simp [hx, hy]
    exact eq ▸ certificate_neg h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem finite_coords :
    ∀ (i : Fin 8) (x y : Fin 14), x.val^2 + y.val^2 = listedPrime i →
      (x.val = (listedGenerator i).re.natAbs ∧ y.val = (listedGenerator i).im.natAbs) ∨
      (x.val = (listedGenerator i).im.natAbs ∧ y.val = (listedGenerator i).re.natAbs) := by
  decide +kernel

/-- The projective certificates cover every Gaussian integer of one of
the eight listed prime norms. -/
theorem certificate_of_listed_prime (d : Bool) (i : Fin 8) {a : G}
    (na : normZ a = listedPrime i) : Certificate d a := by
  have hN : a.re.natAbs^2 + a.im.natAbs^2 = listedPrime i := by
    have H : ((a.re.natAbs : ℤ)^2 + (a.im.natAbs : ℤ)^2) = (listedPrime i : ℤ) := by
      simpa only [Int.natCast_natAbs, sq_abs, normZ] using na
    exact_mod_cast H
  have bound : listedPrime i ≤ 193 := by fin_cases i <;> decide
  have hx : a.re.natAbs < 14 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have hy : a.im.natAbs < 14 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have h := canonical_certificate d i
  rcases finite_coords i ⟨a.re.natAbs,hx⟩ ⟨a.im.natAbs,hy⟩ hN with ⟨hr,hi⟩ | ⟨hr,hi⟩
  · exact certificate_unsigned_coords h hr hi
  · exact certificate_unsigned_coords (certificate_rotate h)
      (by simpa [rotateG] using hr) (by simpa [rotateG] using hi)

/-- Both B and D are excluded at each of the eight listed values of p,
for all Gaussian generators of norm p and all odd primes q and r. -/
theorem no_layout_for_listed_prime (i : Fin 8) {q r : ℕ}
    (hq : q.Prime) (qo : q % 2 = 1) (hr : r.Prime) (ro : r % 2 = 1)
    (d : Bool) {a b c : G}
    (na : normZ a = listedPrime i) (nb : normZ b = q) (nc : normZ c = r) :
    ¬ HasLayout d a b c := by
  have ao : Odd (normZ a) := by
    rw [na]
    fin_cases i <;> norm_num [listedPrime, Int.odd_iff]
  have co : Odd (normZ c) := by
    rw [nc, Int.odd_iff]
    exact_mod_cast ro
  exact no_layout_of_certificate hq qo hr nb nc ao co (certificate_of_listed_prime d i na)

end ThreePrimeResidual.EFEProjective
