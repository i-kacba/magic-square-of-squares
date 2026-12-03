import MagicSquareResearch.EdgeTwoGlobal

/-! The two covers have the same possible lift coordinates under a rational involution. -/

namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

/-- The factor, cubic and ordinate conditions over the rational abscissa. -/
def AffineCover (c : Tuple) (d : CubicProfile) (v t y : ℚ) : Prop :=
  49 < t ∧ t < 5049 ∧ y^2 = t*(t+51)*(t+4851) ∧ quartic t = (2*y*v)^2 ∧
  (∀ i, ∃ r : ℚ, factors t 1 i = (c i : ℚ)*r^2) ∧
  ∃ r₀ r₁ r₂ : ℚ, t = (d.1 : ℚ)*r₀^2 ∧
    t+51 = (d.2.1 : ℚ)*r₁^2 ∧ t+4851 = (d.2.2 : ℚ)*r₂^2

private theorem scale_to_affine {c k : Tuple} {d : CubicProfile} {m n y s r₀ r₁ r₂ : ℤ} {v : ℚ}
    (hn : 0 < n) (hl : 49*n < m) (hu : m < 5049*n)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) (hr : Residual m n y)
    (hv : quartic ((m : ℚ)/n) = (2*((y : ℚ)/(n : ℚ)^2)*v)^2)
    (ns : n = s^2) (e₀ : m = (d.1 : ℤ)*r₀^2)
    (e₁ : m+51*n = (d.2.1 : ℤ)*r₁^2) (e₂ : m+4851*n = (d.2.2 : ℤ)*r₂^2) :
    AffineCover c d v ((m : ℚ)/n) ((y : ℚ)/(n : ℚ)^2) := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have ns' : (n : ℚ) = (s : ℚ)^2 := by exact_mod_cast ns
  have hs : (s : ℚ) ≠ 0 := by
    intro hz
    exact hn'.ne' (by simp [ns', hz])
  have hc : (y : ℚ)^2 = cubic (m : ℚ) (n : ℚ) := by
    have e := hr.1
    unfold cubic at e ⊢
    exact_mod_cast e
  refine ⟨(lt_div_iff₀ hn').mpr (by exact_mod_cast hl),
    (div_lt_iff₀ hn').mpr (by exact_mod_cast hu), ?_, hv, ?_, ?_⟩
  · unfold cubic at hc
    field_simp [hn'.ne']
    linear_combination hc
  · intro i
    refine ⟨(k i : ℚ)/s, ?_⟩
    have eq (j : Fin 4) : factors ((m : ℚ)/n) 1 j = factors (m : ℚ) (n : ℚ) j / n := by
      fin_cases j <;> simp [factors] <;> field_simp [hn'.ne']
    have hf' (j : Fin 4) : factors (m : ℚ) (n : ℚ) j = (c j : ℚ)*(k j : ℚ)^2 := by
      have eid := hf j
      fin_cases j <;> simp [factors] at eid ⊢ <;> exact_mod_cast eid
    rw [eq, hf', ns', div_pow]
    ring
  · have eq₀ : (m : ℚ) = (d.1 : ℚ)*(r₀ : ℚ)^2 := by exact_mod_cast e₀
    have eq₁ : (m : ℚ)+51*(n : ℚ) = (d.2.1 : ℚ)*(r₁ : ℚ)^2 := by exact_mod_cast e₁
    have eq₂ : (m : ℚ)+4851*(n : ℚ) = (d.2.2 : ℚ)*(r₂ : ℚ)^2 := by exact_mod_cast e₂
    refine ⟨(r₀ : ℚ)/s, (r₁ : ℚ)/s, (r₂ : ℚ)/s, ?_, ?_, ?_⟩
    · rw [eq₀, ns', div_pow]
      ring
    · field_simp [hn'.ne', hs]
      linear_combination (s : ℚ)^2*eq₁ + (d.2.1 : ℚ)*(r₁ : ℚ)^2*(ns'.symm)
    · field_simp [hn'.ne', hs]
      linear_combination (s : ℚ)^2*eq₂ + (d.2.2 : ℚ)*(r₂ : ℚ)^2*(ns'.symm)

/-- Inverting the abscissa sends the cover through 189 to the cover
through 1309 and keeps the original value of v. -/
theorem invert_lower_cover {v t y : ℚ} (h : AffineCover lowerCover (21,15,35) v t y) :
    AffineCover upperCover (1309,85,385) v (247401/t) (247401*y/t^2) := by
  obtain ⟨hl,hu,he,hv,hf,r₀,r₁,r₂,e₀,e₁,e₂⟩ := h
  have ht : 0 < t := by linarith
  have et : t = 21*r₀^2 := e₀
  have hn : r₀ ≠ 0 := by
    intro hz
    simp [hz] at et
    linarith
  have inv₁ : 247401/t+51 = 51*(t+4851)/t := by field_simp [ht.ne'] <;> ring
  have inv₂ : 247401/t+4851 = 4851*(t+51)/t := by field_simp [ht.ne'] <;> ring
  have invF₀ : 5049-247401/t = 5049*(t-49)/t := by field_simp [ht.ne'] <;> ring
  have invF₁ : 247401/t+2499 = 2499*(t+99)/t := by field_simp [ht.ne'] <;> ring
  have invF₂ : 247401/t+99 = 99*(t+2499)/t := by field_simp [ht.ne'] <;> ring
  have invF₃ : 247401/t-49 = 49*(5049-t)/t := by field_simp [ht.ne'] <;> ring
  refine ⟨(lt_div_iff₀ ht).mpr (by linarith), (div_lt_iff₀ ht).mpr (by linarith),
    ?_, ?_, ?_, ?_⟩
  · calc
      _ = (247401/t^2)^2*y^2 := by ring
      _ = _ := by
        rw [he, inv₁, inv₂]
        field_simp [ht.ne'] <;> ring
  · have eq : quartic (247401/t) = (247401/t^2)^2*quartic t := by
      unfold quartic
      rw [invF₀, invF₁, invF₂, invF₃]
      field_simp [ht.ne'] <;> ring
    rw [eq, hv]
    ring
  · intro i
    obtain ⟨b₀,f₀⟩ := hf 0
    obtain ⟨b₁,f₁⟩ := hf 1
    obtain ⟨b₂,f₂⟩ := hf 2
    obtain ⟨b₃,f₃⟩ := hf 3
    fin_cases i
    · change t-49*1 = ((35 : ℕ) : ℚ)*b₃^2 at f₃
      norm_num only [mul_one, Nat.cast_ofNat] at f₃
      refine ⟨3*b₃/r₀, ?_⟩
      change 5049*1-247401/t = ((935 : ℕ) : ℚ)*(3*b₃/r₀)^2
      norm_num only [mul_one, Nat.cast_ofNat]
      rw [invF₀, f₃, et]
      field_simp <;> ring
    · change t+99*1 = ((2 : ℕ) : ℚ)*b₂^2 at f₂
      norm_num only [mul_one, Nat.cast_ofNat] at f₂
      refine ⟨b₂/r₀, ?_⟩
      change 247401/t+2499*1 = ((238 : ℕ) : ℚ)*(b₂/r₀)^2
      norm_num only [mul_one, Nat.cast_ofNat]
      rw [invF₁, f₂, et]
      field_simp <;> ring
    · change t+2499*1 = ((42 : ℕ) : ℚ)*b₁^2 at f₁
      norm_num only [mul_one, Nat.cast_ofNat] at f₁
      refine ⟨3*b₁/r₀, ?_⟩
      change 247401/t+99*1 = ((22 : ℕ) : ℚ)*(3*b₁/r₀)^2
      norm_num only [mul_one, Nat.cast_ofNat]
      rw [invF₂, f₁, et]
      field_simp <;> ring
    · change 5049*1-t = ((15 : ℕ) : ℚ)*b₀^2 at f₀
      norm_num only [mul_one, Nat.cast_ofNat] at f₀
      refine ⟨b₀/r₀, ?_⟩
      change 247401/t-49*1 = ((35 : ℕ) : ℚ)*(b₀/r₀)^2
      norm_num only [mul_one, Nat.cast_ofNat]
      rw [invF₃, f₀, et]
      field_simp <;> ring
  · change t+51 = 15*r₁^2 at e₁
    change t+4851 = 35*r₂^2 at e₂
    refine ⟨3/r₀, r₂/r₀, 3*r₁/r₀, ?_, ?_, ?_⟩
    · change 247401/t = 1309*(3/r₀)^2
      rw [et]
      field_simp <;> ring
    · change 247401/t+51 = 85*(r₂/r₀)^2
      rw [inv₁,e₂,et]
      field_simp <;> ring
    · change 247401/t+4851 = 385*(3*r₁/r₀)^2
      rw [inv₂,e₁,et]
      field_simp <;> ring

/-- Every six-square lift is represented on the single cover with the
seven finite factors in the classes of the known point at t = 1309. -/
theorem upper_cover_for_every_lift {v : ℚ} (hl : -25 < v) (hu : v < 25) (hs : SixSquares v) :
    ∃ t y : ℚ, AffineCover upperCover (1309,85,385) v t y := by
  obtain ⟨c,k,m,y,n,hc,cp,hn,ht,ht',hf,hr,hv⟩ := two_classes_cover_every_lift hl hu hs
  have hcp : IsCoprime m (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp)
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hm : 0 < m := by linarith
  have class_eq (c' : Tuple) (he : values c = values c') : c = c' := by
    simp only [values, List.cons.injEq, and_true] at he
    funext i
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2.1
    · exact he.2.2.2
  have hclasses : c = lowerCover ∨ c = upperCover := by
    rcases hc with h | h
    · exact Or.inl (class_eq lowerCover h)
    · exact Or.inr (class_eq upperCover h)
  obtain ⟨s,r₀,r₁,r₂,d,ns,e₀,e₁,e₂,hd⟩ := edge_profiles hcp hn' hm hf hr hclasses
  have ha := scale_to_affine hn' ht ht' hf hr (by push_cast; exact hv) ns e₀ e₁ e₂
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,_,invert_lower_cover ha⟩
  · exact ⟨_,_,ha⟩

theorem upper_collision_abscissa {v t y : ℚ} (h : AffineCover upperCover (1309,85,385) v t y) :
    v^2 = 576 ↔ t = 1309 := by
  obtain ⟨hl,hu,he,hv,_,r₀,_,_,e₀,_,_⟩ := h
  constructor
  · intro hvs
    have ep : (t-189)*(t-1309)*(t+231)*(t+1071) = 0 := by
      rw [quartic_identity, ← he, mul_pow, mul_pow, hvs] at hv
      linear_combination -hv + 196*he
    have hp : (t+231)*(t+1071) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    have hroots : t = 189 ∨ t = 1309 := by
      have hh := mul_eq_zero.mp (show (t-189)*(t-1309)*((t+231)*(t+1071))=0 by
        linear_combination ep)
      rcases mul_eq_zero.mp (hh.resolve_right hp) with h | h <;> first | left; linarith | right; linarith
    rcases hroots with h189 | h1309
    · have hnot : ¬ IsSquare ((189 : ℚ)/1309) := by decide +kernel
      change t = 1309*r₀^2 at e₀
      exact (hnot ((isSquare_iff_exists_sq _).mpr ⟨r₀, by
        rw [h189] at e₀
        linarith⟩)).elim
    · exact h1309
  · intro ht
    rw [ht] at he hv
    rw [mul_pow, mul_pow, he] at hv
    norm_num [quartic] at hv
    linarith

/-- An exact rational-points formulation on one cover. The three
remaining tests are retained individually at the recovered roots. -/
theorem six_iff_single_cover {v : ℚ} (hl : -25 < v) (hu : v < 25) :
    SixSquares v ↔ ∃ t y : ℚ, AffineCover upperCover (1309,85,385) v t y ∧
      let r := recovered t y
      IsSquare (50+2*r.1) ∧ IsSquare (26+r.2.1) ∧ IsSquare (74+r.2.2) := by
  have tests {t y : ℚ} (h : AffineCover upperCover (1309,85,385) v t y) :
      let r := recovered t y
      SixSquares v ↔ IsSquare (50+2*r.1) ∧ IsSquare (26+r.2.1) ∧ IsSquare (74+r.2.2) := by
    obtain ⟨ht,_,he,hv,_,_⟩ := h
    have hy : y ≠ 0 := by
      intro hz
      have hp : 0 < t*(t+51)*(t+4851) := by
        have : 0 < t := by linarith
        positivity
      exact hp.ne' (by simpa [hz] using he.symm)
    exact cover_lift_tests hl hu hy he hv
  constructor
  · intro hs
    obtain ⟨t,y,h⟩ := upper_cover_for_every_lift hl hu hs
    exact ⟨t,y,h,(tests h).mp hs⟩
  · rintro ⟨t,y,h,htests⟩
    exact (tests h).mpr htests

#print axioms invert_lower_cover
#print axioms upper_cover_for_every_lift
#print axioms upper_collision_abscissa
#print axioms six_iff_single_cover

end MagicSquares.Witness.EdgeSieve
