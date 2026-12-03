import MagicSquareResearch.EdgeTwoGlobalKummer

/-! The two surviving edge covers have fixed Kummer profiles on the split cubic. -/

namespace MagicSquares.Witness.EdgeSieve

abbrev lowerCover : Tuple := ![15,42,2,35]
abbrev upperCover : Tuple := ![935,238,22,35]
abbrev CubicProfile := ℕ × ℕ × ℕ

private def Shape {N : ℕ} (d f : ZMod N) : Prop :=
  ∃ r : ZMod N, f = d*r^2

private instance {N : ℕ} [NeZero N] (d f : ZMod N) : Decidable (Shape d f) := by
  unfold Shape
  infer_instance

private def FactorShapes {N : ℕ} (c : Tuple) (m n : ZMod N) : Prop :=
  ∀ i, Shape (c i : ZMod N) (factors m n i)

private instance {N : ℕ} [NeZero N] (c : Tuple) (m n : ZMod N) :
    Decidable (FactorShapes c m n) := by
  unfold FactorShapes
  infer_instance

private def Row {N : ℕ} (c : Tuple) (t : ZMod N) : Prop :=
  FactorShapes c t 1 ∧ ∃ y : ZMod N, Residual t 1 y

private instance {N : ℕ} [NeZero N] (c : Tuple) (t : ZMod N) : Decidable (Row c t) := by
  unfold Row Residual IsSquare
  infer_instance

private def RootShapes {N : ℕ} (d : CubicProfile) (t : ZMod N) : Prop :=
  Shape (d.1 : ZMod N) t ∧ Shape (d.2.1 : ZMod N) (t+51) ∧ Shape (d.2.2 : ZMod N) (t+4851)

private instance {N : ℕ} [NeZero N] (d : CubicProfile) (t : ZMod N) :
    Decidable (RootShapes d t) := by
  unfold RootShapes
  infer_instance

private theorem infinity2 :
    (∀ m : ZMod 2, FactorShapes lowerCover m 0 → m = 0) ∧
    (∀ m : ZMod 2, FactorShapes upperCover m 0 → m = 0) := by decide +kernel

private theorem infinity3 :
    (∀ m : ZMod 3, FactorShapes lowerCover m 0 → m = 0) ∧
    (∀ m : ZMod 3, FactorShapes upperCover m 0 → m = 0) := by decide +kernel

private def rows81 (lower : Bool) : List (ZMod 81) :=
  if lower then [27,54] else [13,40,49,67]

private def rows64 : List (ZMod 64) := [29,61]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem rows81_complete :
    (∀ t, Row lowerCover t → t ∈ rows81 true) ∧
    (∀ t, Row upperCover t → t ∈ rows81 false) := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem rows64_complete :
    (∀ t, Row lowerCover t → t ∈ rows64) ∧
    (∀ t, Row upperCover t → t ∈ rows64) := by decide +kernel

private def candidateProfiles : Finset CubicProfile :=
  ((3927 : ℕ).divisors ×ˢ ((510 : ℕ).divisors ×ˢ (2310 : ℕ).divisors)).filter
    (fun d => IsSquare (d.1*d.2.1*d.2.2))

private def after81 (lower : Bool) : List CubicProfile :=
  if lower then
    [(3,15,5),(3,6,2),(561,51,11),(561,510,110),(21,15,35),(21,6,14),(3927,51,77),(3927,510,770)]
  else
    [(1,1,1),(1,10,10),(187,85,55),(187,34,22),(7,1,7),(7,10,70),(1309,85,385),(1309,34,154)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
private theorem classes81 :
    ∀ d ∈ candidateProfiles, ∀ b : Bool, ∀ t ∈ rows81 b, RootShapes d t →
      d ∈ after81 b := by decide +kernel

private theorem classes64 :
    ∀ b : Bool, ∀ d ∈ after81 b, ∀ t ∈ rows64, RootShapes d t →
      d = if b then (21,15,35) else (1309,85,385) := by decide +kernel

private theorem cast_factors {N : ℕ} [NeZero N] {c k : Tuple} {m n : ℤ}
    (h : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) :
    FactorShapes c (m : ZMod N) n := by
  intro i
  refine ⟨(k i : ZMod N), ?_⟩
  have he := congrArg (fun z : ℤ => (z : ZMod N)) (h i)
  fin_cases i <;> simpa [factors] using he

private theorem cast_residual {N : ℕ} [NeZero N] {m n y : ℤ} (h : Residual m n y) :
    Residual (m : ZMod N) (n : ZMod N) (y : ZMod N) := by
  have sq {z : ℤ} (hs : IsSquare z) : IsSquare (z : ZMod N) := by
    obtain ⟨r, rfl⟩ := hs
    exact ⟨(r : ZMod N), by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cubic] using congrArg (fun z : ℤ => (z : ZMod N)) h.1
  · simpa [testA] using sq h.2.1
  · simpa [testB] using sq h.2.2.1
  · simpa [testC] using sq h.2.2.2

private theorem scaled_residual {R : Type} [CommRing R] {m n y : R}
    (h : Residual m n y) (u : R) : Residual (m*u^2) (n*u^2) (y*u^4) := by
  obtain ⟨he, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  refine ⟨?_, ⟨a*u^4, ?_⟩, ⟨b*u^4, ?_⟩, ⟨c*u^4, ?_⟩⟩
  · unfold cubic at he ⊢; linear_combination u^8*he
  · unfold testA at ha ⊢; linear_combination u^8*ha
  · unfold testB at hb ⊢; linear_combination u^8*hb
  · unfold testC at hc ⊢; linear_combination u^8*hc

private theorem normalized_row {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {c k : Tuple} {d : CubicProfile} {m n y s r₀ r₁ r₂ : ℤ}
    (hInfinity : ∀ t : ZMod p, FactorShapes c t 0 → t = 0) (cp : IsCoprime m n)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) (hr : Residual m n y)
    (ns : n = s^2) (er₀ : m = (d.1 : ℤ)*r₀^2)
    (er₁ : m+51*n = (d.2.1 : ℤ)*r₁^2) (er₂ : m+4851*n = (d.2.2 : ℤ)*r₂^2) :
    ∃ t : ZMod (p^e), Row c t ∧ RootShapes d t := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let R := ZMod (p^e)
  let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs : ¬ p ∣ s.natAbs := by
    intro hd
    have si : (p : ℤ) ∣ s := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have nz : (n : ZMod p) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr
      rw [ns, pow_two]
      exact dvd_mul_of_dvd_left si _
    have hh := cast_factors (N := p) hf
    rw [nz] at hh
    have mz := hInfinity _ hh
    obtain ⟨a,b,ab⟩ := cp
    have eq := congrArg (fun z : ℤ => (z : ZMod p)) ab
    push_cast at eq
    rw [mz, nz, mul_zero, mul_zero, add_zero] at eq
    let : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one eq
  have su : IsUnit (s : R) := by
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hs
    have ha : IsUnit ((|s| : ℤ) : R) := by rwa [←Int.natCast_natAbs, Int.cast_natCast]
    by_cases h : 0 ≤ s
    · rwa [abs_of_nonneg h] at ha
    · rw [abs_of_neg (lt_of_not_ge h), Int.cast_neg] at ha
      simpa using ha.neg
  let u : R := ↑su.unit⁻¹
  have eu : (s : R)*u = 1 := by
    calc
      _ = (↑su.unit : R)*u := congrArg (fun z : R => z*u) su.unit_spec.symm
      _ = 1 := by simp [u]
  have ens : (n : R)*u^2 = 1 := by
    rw [ns, Int.cast_pow, ← mul_pow, eu, one_pow]
  let t : R := (m : R)*u^2
  have chF : FactorShapes c t 1 := by
    rw [← ens]
    intro i
    obtain ⟨r, er⟩ := cast_factors (N := p^e) hf i
    refine ⟨r*u, ?_⟩
    fin_cases i <;> simp [factors, t] at er ⊢ <;> linear_combination u^2*er
  have chY : Residual t 1 ((y : R)*u^4) := by
    rw [← ens]
    exact scaled_residual (cast_residual hr) u
  refine ⟨t, ⟨chF, _, chY⟩, ⟨(r₀ : R)*u, ?_⟩, ⟨(r₁ : R)*u, ?_⟩, ⟨(r₂ : R)*u, ?_⟩⟩
  · have eq : (m : R) = (d.1 : R)*(r₀ : R)^2 := by
      have h := congrArg (Int.castRingHom R) er₀
      simp only [map_mul, map_pow] at h
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
    dsimp [t]
    rw [eq]
    ring
  · have eq : (m : R)+51*(n : R) = (d.2.1 : R)*(r₁ : R)^2 := by
      have h := congrArg (Int.castRingHom R) er₁
      simp only [map_add, map_mul, map_pow, map_ofNat] at h
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
    change (m : R)*u^2 + 51 = _
    calc
      _ = ((m : R)+51*(n : R))*u^2 := by rw [add_mul, mul_assoc, ens, mul_one]
      _ = _ := by rw [eq]; ring
  · have eq : (m : R)+4851*(n : R) = (d.2.2 : R)*(r₂ : R)^2 := by
      have h := congrArg (Int.castRingHom R) er₂
      simp only [map_add, map_mul, map_pow, map_ofNat] at h
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using h
    change (m : R)*u^2 + 4851 = _
    calc
      _ = ((m : R)+4851*(n : R))*u^2 := by rw [add_mul, mul_assoc, ens, mul_one]
      _ = _ := by rw [eq]; ring

set_option maxRecDepth 15000 in
/-- All points of either open cover with the three residual tests have the
split cubic square classes of that cover's repeated-cell point. -/
theorem edge_profiles {c k : Tuple} {m n y : ℤ} (cp : IsCoprime m n)
    (hn : 0 < n) (hm : 0 < m)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) (hr : Residual m n y)
    (hcover : c = lowerCover ∨ c = upperCover) :
    ∃ (s r₀ r₁ r₂ : ℤ) (d : CubicProfile), n = s^2 ∧ m = (d.1 : ℤ)*r₀^2 ∧
      m+51*n = (d.2.1 : ℤ)*r₁^2 ∧ m+4851*n = (d.2.2 : ℤ)*r₂^2 ∧
      ((c = lowerCover ∧ d = (21,15,35)) ∨ (c = upperCover ∧ d = (1309,85,385))) := by
  obtain ⟨d₀,d₁,d₂,s,r₀,r₁,r₂,p₀,p₁,p₂,h₀,h₁,h₂,hs,ns,e₀,e₁,e₂⟩ :=
    cubic_profile hm hn cp hr.1
  lift d₀ to ℕ using p₀.le
  lift d₁ to ℕ using p₁.le
  lift d₂ to ℕ using p₂.le
  let d : CubicProfile := (d₀,d₁,d₂)
  have hmem : d ∈ candidateProfiles := by
    simp only [candidateProfiles, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, d]
    exact ⟨⟨⟨by exact_mod_cast h₀, by decide⟩, ⟨by exact_mod_cast h₁, by decide⟩,
      ⟨by exact_mod_cast h₂, by decide⟩⟩, Int.isSquare_natCast_iff.mp (by exact_mod_cast hs)⟩
  have get81 (h : ∀ t : ZMod 3, FactorShapes c t 0 → t = 0) :
      ∃ t : ZMod 81, Row c t ∧ RootShapes d t :=
    normalized_row (e := 4) (by decide) (by decide) h cp hf hr ns e₀ e₁ e₂
  have get64 (h : ∀ t : ZMod 2, FactorShapes c t 0 → t = 0) :
      ∃ t : ZMod 64, Row c t ∧ RootShapes d t :=
    normalized_row (e := 6) (by decide) (by decide) h cp hf hr ns e₀ e₁ e₂
  refine ⟨s,r₀,r₁,r₂,d,ns,e₀,e₁,e₂,?_⟩
  rcases hcover with rfl | rfl
  · obtain ⟨t, ht, hroots⟩ := get81 infinity3.1
    obtain ⟨u, hu, hroots'⟩ := get64 infinity2.1
    have h := classes81 d hmem true t (rows81_complete.1 t ht) hroots
    exact Or.inl ⟨rfl, classes64 true d h u (rows64_complete.1 u hu) hroots'⟩
  · obtain ⟨t, ht, hroots⟩ := get81 infinity3.2
    obtain ⟨u, hu, hroots'⟩ := get64 infinity2.2
    have h := classes81 d hmem false t (rows81_complete.2 t ht) hroots
    exact Or.inr ⟨rfl, classes64 false d h u (rows64_complete.2 u hu) hroots'⟩

#print axioms edge_profiles

end MagicSquares.Witness.EdgeSieve
