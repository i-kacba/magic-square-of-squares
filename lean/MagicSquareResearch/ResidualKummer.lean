import Mathlib

/-! Local restrictions after the four edge entries have been grouped in two squareclasses. -/

namespace MagicSquareResidualKummer

/-- The five ordinary roots are e, r, s, t, w. The four edge entries
are d₁a², d₁b², d₂c², d₂h² in the order A, B, C, D. -/
structure Rep where
  e : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  h : ℕ
  d₁ : ℕ
  d₂ : ℕ
  a_pos : 0 < a
  c_pos : 0 < c
  sf₁ : Squarefree d₁
  sf₂ : Squarefree d₂
  ab : d₁ * a ^ 2 + d₁ * b ^ 2 = 2 * r ^ 2
  cd : d₂ * c ^ 2 + d₂ * h ^ 2 = 2 * s ^ 2
  ac : d₁ * a ^ 2 + d₂ * c ^ 2 = 2 * t ^ 2
  bd : d₁ * b ^ 2 + d₂ * h ^ 2 = 2 * w ^ 2
  ad : d₁ * a ^ 2 + d₂ * h ^ 2 = 2 * e ^ 2
  bc : d₁ * b ^ 2 + d₂ * c ^ 2 = 2 * e ^ 2
  primitive : ∀ p : ℕ, p.Prime →
    ¬(p ∣ e ∧ p ∣ r ∧ p ∣ s ∧ p ∣ t ∧ p ∣ w ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ h)

namespace Rep

def A (g : Rep) : ℕ := g.d₁ * g.a ^ 2
def B (g : Rep) : ℕ := g.d₁ * g.b ^ 2
def C (g : Rep) : ℕ := g.d₂ * g.c ^ 2
def D (g : Rep) : ℕ := g.d₂ * g.h ^ 2

private theorem opposite (g : Rep) : g.r ^ 2 + g.s ^ 2 = 2 * g.e ^ 2 ∧
    g.t ^ 2 + g.w ^ 2 = 2 * g.e ^ 2 := by
  have := g.ab
  have := g.cd
  have := g.ac
  have := g.bd
  have := g.ad
  have := g.bc
  omega

private theorem reconstruct (g : Rep) :
    g.A + g.e ^ 2 = g.r ^ 2 + g.t ^ 2 ∧ g.B + g.e ^ 2 = g.r ^ 2 + g.w ^ 2 ∧
    g.C + g.e ^ 2 = g.s ^ 2 + g.t ^ 2 ∧ g.D + g.e ^ 2 = g.s ^ 2 + g.w ^ 2 := by
  have := g.ab
  have := g.cd
  have := g.ac
  have := g.bd
  have := g.ad
  have := g.bc
  unfold A B C D
  omega

private def swap (g : Rep) : Rep where
  e := g.e
  r := g.s
  s := g.r
  t := g.t
  w := g.w
  a := g.c
  b := g.h
  c := g.a
  h := g.b
  d₁ := g.d₂
  d₂ := g.d₁
  a_pos := g.c_pos
  c_pos := g.a_pos
  sf₁ := g.sf₂
  sf₂ := g.sf₁
  ab := g.cd
  cd := g.ab
  ac := by simpa only [add_comm] using g.ac
  bd := by simpa only [add_comm] using g.bd
  ad := by simpa only [add_comm] using g.bc
  bc := by simpa only [add_comm] using g.ad
  primitive p hp := by
    rintro ⟨e, s, r, t, w, c, h, a, b⟩
    exact g.primitive p hp ⟨e, r, s, t, w, a, b, c, h⟩

private theorem twisted_dvd_of_sq_dvd {p d x : ℕ} (hp : p.Prime) (hd : Squarefree d)
    (h : p ^ 2 ∣ d * x ^ 2) : p ∣ x := by
  by_contra hn
  have cp : (p ^ 2).Coprime (x ^ 2) := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).pow_right 2
  exact Nat.squarefree_iff_prime_squarefree.mp hd p hp
    (by simpa only [pow_two] using cp.dvd_of_dvd_mul_right h)

private theorem ordinary_primitive (g : Rep) {p : ℕ} (hp : p.Prime)
    (he : p ∣ g.e) (hr : p ∣ g.r) (hs : p ∣ g.s) (ht : p ∣ g.t) (hw : p ∣ g.w) : False := by
  obtain ⟨ea, eb, ec, ed⟩ := g.reconstruct
  have edge {X y z : ℕ} (eq : X + g.e ^ 2 = y ^ 2 + z ^ 2)
      (hy : p ∣ y) (hz : p ∣ z) : p ^ 2 ∣ X := by
    have hh := dvd_add (pow_dvd_pow_of_dvd hy 2) (pow_dvd_pow_of_dvd hz 2)
    rw [← eq] at hh
    exact (Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd he 2)).mpr hh
  exact g.primitive p hp ⟨he, hr, hs, ht, hw,
    twisted_dvd_of_sq_dvd hp g.sf₁ (edge ea hr ht), twisted_dvd_of_sq_dvd hp g.sf₁ (edge eb hr hw),
    twisted_dvd_of_sq_dvd hp g.sf₂ (edge ec hs ht), twisted_dvd_of_sq_dvd hp g.sf₂ (edge ed hs hw)⟩

private theorem opposite_parity {q x y : ℕ} (h : x ^ 2 + y ^ 2 = 2 * q ^ 2) :
    x % 2 = q % 2 ∧ y % 2 = q % 2 := by
  have hc : (x : ZMod 4) ^ 2 + (y : ZMod 4) ^ 2 = 2 * (q : ZMod 4) ^ 2 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod 4)) h
  have table : ∀ x y q : ZMod 4, x ^ 2 + y ^ 2 = 2 * q ^ 2 →
      x.val % 2 = q.val % 2 ∧ y.val % 2 = q.val % 2 := by decide +kernel
  have hh := table _ _ _ hc
  simp only [ZMod.val_natCast] at hh
  omega

theorem center_odd (g : Rep) : Odd g.e := by
  by_contra hn
  have he : 2 ∣ g.e := by
    rw [Nat.odd_iff] at hn
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have p := opposite_parity g.opposite.1
  have q := opposite_parity g.opposite.2
  simp only [Nat.dvd_iff_mod_eq_zero] at he
  exact g.ordinary_primitive Nat.prime_two (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem odd_square8 {x : ℕ} (h : x % 2 = 1) : (x : ZMod 8) ^ 2 = 1 := by
  have table : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1 := by decide +kernel
  exact table x (by rw [ZMod.val_natCast]; omega)

theorem edges_mod_eight (g : Rep) : g.A % 8 = 1 ∧ g.B % 8 = 1 ∧ g.C % 8 = 1 ∧ g.D % 8 = 1 := by
  have he := Nat.odd_iff.mp g.center_odd
  obtain ⟨hr, hs⟩ := opposite_parity g.opposite.1
  obtain ⟨ht, hw⟩ := opposite_parity g.opposite.2
  obtain ⟨ea, eb, ec, ed⟩ := g.reconstruct
  have edge {X y z : ℕ} (h : X + g.e ^ 2 = y ^ 2 + z ^ 2)
      (hy : y % 2 = 1) (hz : z % 2 = 1) : X % 8 = 1 := by
    have c : (X : ZMod 8) + (g.e : ZMod 8) ^ 2 = (y : ZMod 8) ^ 2 + (z : ZMod 8) ^ 2 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod 8)) h
    rw [odd_square8 he, odd_square8 hy, odd_square8 hz] at c
    have e : (X : ZMod 8) = 1 := add_right_cancel c
    have one : (1 : ZMod 8).val = 1 := by decide
    simpa only [ZMod.val_natCast, one] using congrArg ZMod.val e
  exact ⟨edge ea (hr.trans he) (ht.trans he), edge eb (hr.trans he) (hw.trans he),
    edge ec (hs.trans he) (ht.trans he), edge ed (hs.trans he) (hw.trans he)⟩

private theorem prime_d₁_ne_two (g : Rep) {p : ℕ} (h : p ∣ g.d₁) : p ≠ 2 := by
  rintro rfl
  have ha : 2 ∣ g.A := dvd_mul_of_dvd_left h _
  have hm := g.edges_mod_eight.1
  rw [Nat.dvd_iff_mod_eq_zero] at ha
  omega

private theorem not_dvd_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬p ∣ 2 :=
  fun h => h2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)

private theorem ordinary_dvd_of_edges {p X Y z : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hx : p ∣ X) (hy : p ∣ Y) (hz : X + Y = 2 * z ^ 2) : p ∣ z := by
  have hd := dvd_add hx hy
  rw [hz] at hd
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left (not_dvd_two hp h2))

private theorem no_all_edges (g : Rep) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (he : p ∣ g.e) (ha : p ∣ g.A) (hb : p ∣ g.B) (hc : p ∣ g.C) (hd : p ∣ g.D) : False :=
  g.ordinary_primitive hp he (ordinary_dvd_of_edges hp h2 ha hb g.ab)
    (ordinary_dvd_of_edges hp h2 hc hd g.cd) (ordinary_dvd_of_edges hp h2 ha hc g.ac)
    (ordinary_dvd_of_edges hp h2 hb hd g.bd)

private theorem d₁_not_dvd_center (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₁) : ¬p ∣ g.e := by
  intro he
  have ha : p ∣ g.A := dvd_mul_of_dvd_left hd _
  have hb : p ∣ g.B := dvd_mul_of_dvd_left hd _
  have ds : p ∣ 2 * g.e ^ 2 := dvd_mul_of_dvd_right (dvd_pow he (by decide)) _
  have sumD : p ∣ g.A + g.D := g.ad.symm ▸ ds
  have sumC : p ∣ g.B + g.C := g.bc.symm ▸ ds
  exact g.no_all_edges hp (g.prime_d₁_ne_two hd) he ha hb
    ((Nat.dvd_add_iff_right hb).mpr sumC) ((Nat.dvd_add_iff_right ha).mpr sumD)

theorem coprime_classes (g : Rep) : g.d₁.Coprime g.d₂ ∧ (g.d₁ * g.d₂).Coprime g.e := by
  constructor
  · by_contra hn
    obtain ⟨p, hp, hd, hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact g.d₁_not_dvd_center hp hd (ordinary_dvd_of_edges hp (g.prime_d₁_ne_two hd)
      (dvd_mul_of_dvd_left hd _ : p ∣ g.A) (dvd_mul_of_dvd_left hd' _ : p ∣ g.D) g.ad)
  · by_contra hn
    obtain ⟨p, hp, hd, he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact g.d₁_not_dvd_center hp hd he
    · exact g.swap.d₁_not_dvd_center hp hd he

private theorem corner_divisible (g : Rep) {p : ℕ} (hp : p.Prime) (hp1 : p ∣ g.d₁) : p ∣ g.r :=
  ordinary_dvd_of_edges hp (g.prime_d₁_ne_two hp1)
    (dvd_mul_of_dvd_left hp1 _ : p ∣ g.A) (dvd_mul_of_dvd_left hp1 _ : p ∣ g.B) g.ab

private theorem prime_d₁_mod_four (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₁) : p % 4 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 := g.prime_d₁_ne_two hd
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_contra hn
  have h3 : p % 4 = 3 := by omega
  have r0 : g.r ≠ 0 := by
    have ha : 0 < g.d₁ * g.a ^ 2 := mul_pos (Nat.pos_of_ne_zero g.sf₁.ne_zero) (pow_pos g.a_pos 2)
    have h := g.ab
    intro eq
    rw [eq] at h
    omega
  have norm : 2 * g.d₁ * g.r ^ 2 = (g.d₁ * g.a) ^ 2 + (g.d₁ * g.b) ^ 2 := by
    calc
      _ = g.d₁ * (2 * g.r ^ 2) := by ring
      _ = _ := by rw [← g.ab]; ring
  have hpval : padicValNat p g.d₁ = 1 := by
    rw [← Nat.factorization_def _ hp]
    exact Nat.factorization_eq_one_of_squarefree g.sf₁ hp hd
  have pmem : p ∈ (2 * g.d₁ * g.r ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _),
      mul_ne_zero (mul_ne_zero (by decide) g.sf₁.ne_zero) (pow_ne_zero _ r0)⟩
  have even := (Nat.eq_sq_add_sq_iff.mp ⟨_, _, norm⟩) p pmem h3
  rw [padicValNat.mul (mul_ne_zero (by decide) g.sf₁.ne_zero) (pow_ne_zero _ r0),
    padicValNat.mul (by decide) g.sf₁.ne_zero, padicValNat.eq_zero_of_not_dvd (not_dvd_two hp h2),
    hpval, padicValNat.pow] at even
  obtain ⟨k, hk⟩ := even
  omega

theorem prime_d₁_residues (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₁) :
    p % 8 = 1 ∧ IsSquare (2 : ZMod p) ∧ IsSquare (-1 : ZMod p) ∧ IsSquare (g.d₂ : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 := g.prime_d₁_ne_two hd
  have h2Z : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (not_dvd_two hp h2)
  have he : (g.e : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (g.d₁_not_dvd_center hp hd)
  have hd0 : (g.d₁ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have r0 : (g.r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (g.corner_divisible hp hd)
  have op : (g.r : ZMod p) ^ 2 + (g.s : ZMod p) ^ 2 = 2 * (g.e : ZMod p) ^ 2 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) g.opposite.1
  rw [r0, zero_pow (by decide), zero_add] at op
  have sq2 : IsSquare (2 : ZMod p) := (isSquare_iff_exists_sq _).mpr
    ⟨(g.s : ZMod p) / g.e, by field_simp [he]; linear_combination -op⟩
  have ec : (g.d₂ : ZMod p) * (g.c : ZMod p) ^ 2 = 2 * (g.e : ZMod p) ^ 2 := by
    have hh : (g.d₁ : ZMod p) * (g.b : ZMod p) ^ 2 + (g.d₂ : ZMod p) * (g.c : ZMod p) ^ 2 =
        2 * (g.e : ZMod p) ^ 2 := by simpa using congrArg (fun n : ℕ => (n : ZMod p)) g.bc
    simpa [hd0] using hh
  have c0 : (g.c : ZMod p) ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by decide), mul_zero] at ec
    exact mul_ne_zero h2Z (pow_ne_zero _ he) ec.symm
  have sqd : IsSquare (g.d₂ : ZMod p) := (isSquare_iff_exists_sq _).mpr
    ⟨(g.s : ZMod p) / g.c, by field_simp [c0]; linear_combination ec - op⟩
  have h4 := g.prime_d₁_mod_four hp hd
  have sqneg := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p % 4 ≠ 3)
  have h8 : p % 8 = 1 := by
    rcases (ZMod.exists_sq_eq_two_iff (p := p) h2).mp sq2 with h | h <;> omega
  exact ⟨h8, sq2, sqneg, sqd⟩

theorem prime_d₂_residues (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₂) :
    p % 8 = 1 ∧ IsSquare (2 : ZMod p) ∧ IsSquare (-1 : ZMod p) ∧ IsSquare (g.d₁ : ZMod p) :=
  g.swap.prime_d₁_residues hp hd

private theorem class_dvd_corner (g : Rep) : g.d₁ ∣ g.r := by
  apply g.sf₁.isRadical 2
  have hd : g.d₁ ∣ 2 * g.r ^ 2 := by
    rw [← g.ab]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hc : g.d₁.Coprime 2 := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => g.prime_d₁_ne_two h rfl) |>.symm
  exact hc.dvd_of_dvd_mul_left hd

private theorem edge_difference (g : Rep) : (g.B : ℤ) - g.A = (g.D : ℤ) - g.C := by
  have a : (g.A : ℤ) + g.D = 2 * (g.e : ℤ) ^ 2 := by exact_mod_cast g.ad
  have b : (g.B : ℤ) + g.C = 2 * (g.e : ℤ) ^ 2 := by exact_mod_cast g.bc
  omega

theorem support_divisibility (g : Rep) :
    g.d₁ ∣ g.r ∧ g.d₂ ∣ g.s ∧ ((g.d₁ * g.d₂ : ℕ) : ℤ) ∣ (g.B : ℤ) - g.A := by
  have h₁ : (g.d₁ : ℤ) ∣ (g.B : ℤ) - g.A := dvd_sub
    (by simp [B]) (by simp [A])
  have h₂ : (g.d₂ : ℤ) ∣ (g.B : ℤ) - g.A := by
    rw [g.edge_difference]
    exact dvd_sub (by simp [D]) (by simp [C])
  have hc : IsCoprime (g.d₁ : ℤ) (g.d₂ : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using g.coprime_classes.1)
  exact ⟨g.class_dvd_corner, g.swap.class_dvd_corner,
    by simpa only [Nat.cast_mul] using hc.mul_dvd h₁ h₂⟩


/-- The normalized horizontal offset. -/
def offsetV (g : Rep) : ℚ := ((g.B : ℚ) - g.A) / (2 * (g.e : ℚ) ^ 2)

/-- The product of the two normalized ordinary roots on the first axis. -/
def cornerRootProduct (g : Rep) : ℚ := (g.r : ℚ) * g.s / (g.e : ℚ) ^ 2

private theorem dvd_reduced_num {d m : ℕ} {n : ℤ} (hm : m ≠ 0) (cp : d.Coprime m)
    (hd : (d : ℤ) ∣ n) : (d : ℤ) ∣ (((n : ℚ) / m).num) := by
  let q := (n : ℚ) / m
  have hc : IsCoprime (d : ℤ) (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp)
  have he : (q.num : ℚ) / q.den = (n : ℚ) / m := q.num_div_den
  have cross := (div_eq_div_iff (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast hm)).mp he
  have crossInt : q.num * (m : ℤ) = n * (q.den : ℤ) := by exact_mod_cast cross
  exact hc.dvd_of_dvd_mul_right (crossInt.symm ▸ dvd_mul_of_dvd_left hd _)

theorem normalized_support (g : Rep) :
    (g.d₁ : ℤ) ∣ (((g.r : ℚ) / g.e).num) ∧
    (g.d₂ : ℤ) ∣ (((g.s : ℚ) / g.e).num) ∧
    ((g.d₁ * g.d₂ : ℕ) : ℤ) ∣ g.offsetV.num ∧
    ((g.d₁ * g.d₂ : ℕ) : ℤ) ∣ g.cornerRootProduct.num := by
  obtain ⟨hr, hs, hv⟩ := g.support_divisibility
  have e0 : g.e ≠ 0 := by
    have := Nat.odd_iff.mp g.center_odd
    omega
  have cp := g.coprime_classes.2
  have cp₁ : g.d₁.Coprime g.e := cp.coprime_dvd_left (dvd_mul_right _ _)
  have cp₂ : g.d₂.Coprime g.e := cp.coprime_dvd_left (dvd_mul_left _ _)
  have cpPow := cp.pow_right 2
  have cpTwo : (g.d₁ * g.d₂).Coprime 2 := by
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · exact g.prime_d₁_ne_two h rfl
    · exact g.swap.prime_d₁_ne_two h rfl
  have cpOffset : (g.d₁ * g.d₂).Coprime (2 * g.e ^ 2) := cpTwo.mul_right cpPow
  refine ⟨dvd_reduced_num e0 cp₁ (by exact_mod_cast hr), dvd_reduced_num e0 cp₂ (by exact_mod_cast hs), ?_, ?_⟩
  · have hh := dvd_reduced_num (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero 2 e0)) cpOffset hv
    simpa [offsetV] using hh
  · have hp : (g.d₁ * g.d₂ : ℤ) ∣ (g.r : ℤ) * g.s := by exact_mod_cast (mul_dvd_mul hr hs)
    have hh := dvd_reduced_num (pow_ne_zero 2 e0) cpPow hp
    simpa [cornerRootProduct] using hh

theorem normalized_support_gcd (g : Rep) :
    g.d₁ * g.d₂ ∣ Nat.gcd g.offsetV.num.natAbs g.cornerRootProduct.num.natAbs := by
  exact Nat.dvd_gcd
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr g.normalized_support.2.2.1)
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr g.normalized_support.2.2.2)

theorem classes_one_of_gcd_one (g : Rep)
    (h : Nat.gcd g.offsetV.num.natAbs g.cornerRootProduct.num.natAbs = 1) :
    g.d₁ = 1 ∧ g.d₂ = 1 := by
  have hm := g.normalized_support_gcd
  rw [h] at hm
  exact ⟨Nat.dvd_one.mp ((dvd_mul_right _ _).trans hm),
    Nat.dvd_one.mp ((dvd_mul_left _ _).trans hm)⟩

theorem full_edges_of_gcd_one (g : Rep)
    (h : Nat.gcd g.offsetV.num.natAbs g.cornerRootProduct.num.natAbs = 1) :
    IsSquare g.A ∧ IsSquare g.B ∧ IsSquare g.C ∧ IsSquare g.D := by
  obtain ⟨h₁, h₂⟩ := g.classes_one_of_gcd_one h
  exact ⟨⟨g.a, by simp [A, h₁, pow_two]⟩, ⟨g.b, by simp [B, h₁, pow_two]⟩,
    ⟨g.c, by simp [C, h₂, pow_two]⟩, ⟨g.h, by simp [D, h₂, pow_two]⟩⟩


/-- Each prime in the first residual class occurs to an odd exponent in the
normalized offset, strictly below twice its exponent in the ordinary corner root. -/
theorem prime_d₁_offset_valuation (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₁) :
    padicValRat p g.offsetV = 1 + 2 * padicValRat p (g.a : ℚ) ∧
      padicValRat p g.offsetV < 2 * padicValRat p (g.r : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let V := padicValRat p
  have v2 : V 2 = 0 := by
    change padicValRat p ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (not_dvd_two hp (g.prime_d₁_ne_two hd))]
    norm_num
  have d0 : (g.d₁ : ℚ) ≠ 0 := by exact_mod_cast g.sf₁.ne_zero
  have v1 : V (g.d₁ : ℚ) = 1 := by
    change padicValRat p (g.d₁ : ℚ) = 1
    rw [padicValRat.of_nat, ← Nat.factorization_def _ hp, Nat.factorization_eq_one_of_squarefree g.sf₁ hp hd]
    norm_num
  have a0 : (g.a : ℚ) ≠ 0 := by exact_mod_cast g.a_pos.ne'
  have b0 : (g.b : ℚ) ≠ 0 := by
    have hb := g.edges_mod_eight.2.1
    intro eb
    have eb' : g.b = 0 := by exact_mod_cast eb
    simp [B, eb'] at hb
  have A0 : (g.A : ℚ) ≠ 0 := by unfold A; push_cast; positivity
  have B0 : (g.B : ℚ) ≠ 0 := by unfold B; push_cast; positivity
  have row : (g.A : ℚ) + (g.B : ℚ) = 2 * (g.r : ℚ) ^ 2 := by exact_mod_cast g.ab
  have r0 : (g.r : ℚ) ≠ 0 := by
    have ha : 0 < (g.A : ℚ) := by unfold A; push_cast; positivity
    intro er
    rw [er] at row
    nlinarith only [row, ha, Nat.cast_nonneg (α := ℚ) g.B]
  have e0 : (g.e : ℚ) ≠ 0 := by
    have h := Nat.odd_iff.mp g.center_odd
    exact_mod_cast (show g.e ≠ 0 by omega)
  have va : V (g.A : ℚ) = 1 + 2 * V (g.a : ℚ) := by
    unfold A
    push_cast
    rw [show V ((g.d₁ : ℚ) * (g.a : ℚ) ^ 2) =
      V (g.d₁ : ℚ) + V ((g.a : ℚ) ^ 2) from padicValRat.mul d0 (pow_ne_zero _ a0), v1]
    simp [V]
  have vb : V (g.B : ℚ) = 1 + 2 * V (g.b : ℚ) := by
    unfold B
    push_cast
    rw [show V ((g.d₁ : ℚ) * (g.b : ℚ) ^ 2) =
      V (g.d₁ : ℚ) + V ((g.b : ℚ) ^ 2) from padicValRat.mul d0 (pow_ne_zero _ b0), v1]
    simp [V]
  have twice {x : ℚ} (hx : x ≠ 0) : V (2 * x) = V x := by
    rw [show V (2 * x) = V 2 + V x from padicValRat.mul (by norm_num) hx, v2, zero_add]
  have vr : V (2 * (g.r : ℚ) ^ 2) = 2 * V (g.r : ℚ) := by
    rw [twice (pow_ne_zero _ r0)]
    simp [V]
  have bform : (g.B : ℚ) = 2 * (g.r : ℚ) ^ 2 + -(g.A : ℚ) := by linarith only [row]
  have vbmin : V (g.B : ℚ) = min (2 * V (g.r : ℚ)) (V (g.A : ℚ)) := by
    rw [bform, show V (2 * (g.r : ℚ) ^ 2 + -(g.A : ℚ)) =
      min (V (2 * (g.r : ℚ) ^ 2)) (V (-(g.A : ℚ))) from
      padicValRat.add_eq_min (bform ▸ B0) (by positivity) (neg_ne_zero.mpr A0)
        (by change V (2 * (g.r : ℚ) ^ 2) ≠ V (-(g.A : ℚ))
            rw [show V (-(g.A : ℚ)) = V (g.A : ℚ) from padicValRat.neg _, vr, va]
            omega),
      show V (-(g.A : ℚ)) = V (g.A : ℚ) from padicValRat.neg _, vr]
  have less : V (g.A : ℚ) < 2 * V (g.r : ℚ) := by omega
  have diff : (g.B : ℚ) - g.A = 2 * (g.r : ℚ) ^ 2 + -(2 * (g.A : ℚ)) := by linarith only [row]
  have vA2 : V (-(2 * (g.A : ℚ))) = V (g.A : ℚ) := by
    rw [show V (-(2 * (g.A : ℚ))) = V (2 * (g.A : ℚ)) from padicValRat.neg _, twice A0]
  have diff0 : (g.B : ℚ) - g.A ≠ 0 := by
    intro h
    have eq : 2 * (g.r : ℚ) ^ 2 = 2 * (g.A : ℚ) := by linarith only [diff, h]
    have vv := congrArg V eq
    rw [vr, twice A0] at vv
    omega
  have vDiff : V ((g.B : ℚ) - g.A) = V (g.A : ℚ) := by
    rw [diff, show V (2 * (g.r : ℚ) ^ 2 + -(2 * (g.A : ℚ))) =
        min (V (2 * (g.r : ℚ) ^ 2)) (V (-(2 * (g.A : ℚ)))) from
      padicValRat.add_eq_min (diff ▸ diff0) (by positivity)
        (neg_ne_zero.mpr (mul_ne_zero (by norm_num) A0))
        (by change V (2 * (g.r : ℚ) ^ 2) ≠ V (-(2 * (g.A : ℚ)))
            rw [vr, vA2]
            omega), vr, vA2, min_eq_right (by omega)]
  have ve : V (g.e : ℚ) = 0 := by
    change padicValRat p (g.e : ℚ) = 0
    simp [padicValNat.eq_zero_of_not_dvd (g.d₁_not_dvd_center hp hd)]
  have vOffset : V g.offsetV = V (g.A : ℚ) := by
    unfold offsetV
    rw [show V (((g.B : ℚ) - g.A) / (2 * (g.e : ℚ) ^ 2)) =
        V ((g.B : ℚ) - g.A) - V (2 * (g.e : ℚ) ^ 2) from
      padicValRat.div diff0 (by positivity), vDiff, twice (pow_ne_zero _ e0)]
    simp [V, show padicValRat p (g.e : ℚ) = 0 from ve]
  change V g.offsetV = 1 + 2 * V (g.a : ℚ) ∧ V g.offsetV < 2 * V (g.r : ℚ)
  omega

theorem prime_d₂_offset_valuation (g : Rep) {p : ℕ} (hp : p.Prime) (hd : p ∣ g.d₂) :
    padicValRat p g.offsetV = 1 + 2 * padicValRat p (g.c : ℚ) ∧
      padicValRat p g.offsetV < 2 * padicValRat p (g.s : ℚ) := by
  have he : g.swap.offsetV = g.offsetV := by
    have eq : (g.D : ℚ) - g.C = (g.B : ℚ) - g.A := by exact_mod_cast g.edge_difference.symm
    change ((g.D : ℚ) - g.C) / (2 * (g.e : ℚ) ^ 2) = ((g.B : ℚ) - g.A) / (2 * (g.e : ℚ) ^ 2)
    rw [eq]
  have h := g.swap.prime_d₁_offset_valuation hp hd
  rw [he] at h
  exact h

/-- The shared normalization, parity, coprimality, and the two local residue conditions. -/
theorem certificate (g : Rep) :
    Odd g.e ∧
      (g.A % 8 = 1 ∧ g.B % 8 = 1 ∧ g.C % 8 = 1 ∧ g.D % 8 = 1) ∧
      g.d₁.Coprime g.d₂ ∧ (g.d₁ * g.d₂).Coprime g.e ∧
      (∀ p : ℕ, p.Prime → p ∣ g.d₁ →
        p % 8 = 1 ∧ IsSquare (2 : ZMod p) ∧ IsSquare (-1 : ZMod p) ∧ IsSquare (g.d₂ : ZMod p)) ∧
      (∀ p : ℕ, p.Prime → p ∣ g.d₂ →
        p % 8 = 1 ∧ IsSquare (2 : ZMod p) ∧ IsSquare (-1 : ZMod p) ∧ IsSquare (g.d₁ : ZMod p)) :=
  ⟨g.center_odd, g.edges_mod_eight, g.coprime_classes.1, g.coprime_classes.2,
    fun _ => g.prime_d₁_residues, fun _ => g.prime_d₂_residues⟩

#print axioms certificate
#print axioms support_divisibility
#print axioms normalized_support
#print axioms normalized_support_gcd
#print axioms full_edges_of_gcd_one
#print axioms prime_d₁_offset_valuation
#print axioms prime_d₂_offset_valuation

end Rep
end MagicSquareResidualKummer
