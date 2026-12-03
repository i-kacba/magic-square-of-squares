import MagicSquareResearch.WitnessRankThree

/-! Projective certificates for the three possible middle abscissae of
the Johnstone–Spearman sections, and the lift at `t = 1/2`. -/

namespace MagicSquares.Witness.RankThree

open Elliptic

private def reducedHom {R : Type} [CommRing R] (n d : R) : Fin 3 → R :=
  ![n^5-n^4*d-522*n^3*d^2-6088*n^2*d^3-32240*n*d^4-62400*d^5,
    n^6+4*n^5*d-302*n^4*d^2-3712*n^3*d^3-22936*n^2*d^4-80320*n*d^5-124800*d^6,
    n^6+13*n^5*d-86*n^4*d^2-3424*n^3*d^3-37984*n^2*d^4-227200*n*d^5-499200*d^6]

private def scalingDegree (i : Fin 3) : ℕ := ![5,6,6] i

def residual {R : Type} [CommRing R] (q : R) (i : Fin 3) : R :=
  3*numerator q i - (numerator q 0+numerator q 1+numerator q 2)

private theorem residual_factor (q : ℚ) (i : Fin 3) :
    residual q i = (![q-4, -2, 1] : Fin 3 → ℚ) i * reducedHom q 1 i := by
  fin_cases i <;> simp [residual, numerator, reducedHom] <;> ring

private theorem projective_seventeen :
    ∀ n d : ZMod 17, reducedHom n d 0 = 0 → n = 0 ∧ d = 0 := by decide +kernel

private theorem projective_seven_middle :
    ∀ n d : ZMod 7, reducedHom n d 1 = 0 → n = 0 ∧ d = 0 := by decide +kernel

private theorem projective_seven_last :
    ∀ n d : ZMod 7, reducedHom n d 2 = 0 → n = 0 ∧ d = 0 := by decide +kernel

private theorem primitive_reduced_ne_zero_of_mod (p : ℕ) (hp : ¬ p ∣ 1) (i : Fin 3)
    (hmod : ∀ n d : ZMod p, reducedHom n d i = 0 → n = 0 ∧ d = 0)
    (n : ℤ) (d : ℕ) (h : n.natAbs.Coprime d) : reducedHom n (d : ℤ) i ≠ 0 := by
  intro hz
  have reduction (n d : ℤ) (i : Fin 3) :
      ((reducedHom n d i : ℤ) : ZMod p) = reducedHom (n : ZMod p) (d : ZMod p) i := by
    fin_cases i <;> simp [reducedHom]
  obtain ⟨hn, hd⟩ := hmod (n : ZMod p) (d : ZMod p) (by
    rw [← Int.cast_natCast, ← reduction, hz, Int.cast_zero])
  have hnd : p ∣ n.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn)
  have hdd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd
  exact hp (h.gcd_eq_one ▸ Nat.dvd_gcd hnd hdd)

private theorem reduced_nonzero (q : ℚ) (i : Fin 3) : reducedHom q 1 i ≠ 0 := by
  intro hz
  have hden : (q.den : ℚ) ≠ 0 := by have := q.den_pos; positivity
  have hq : (q.num : ℚ)/(q.den : ℚ) = q := Rat.num_div_den q
  have scale (n d : ℚ) (hd : d ≠ 0) (i : Fin 3) :
      reducedHom n d i = d^(scalingDegree i) * reducedHom (n/d) 1 i := by
    fin_cases i <;> simp [reducedHom, scalingDegree] <;> field_simp
  have hcast : ((reducedHom q.num (q.den : ℤ) i : ℤ) : ℚ) =
      reducedHom (q.num : ℚ) (q.den : ℚ) i := by
    fin_cases i <;> simp [reducedHom]
  rw [scale _ _ hden i, hq, hz, mul_zero] at hcast
  have hzero : reducedHom q.num (q.den : ℤ) i = 0 := by exact_mod_cast hcast
  fin_cases i
  · exact primitive_reduced_ne_zero_of_mod 17 (by decide) 0 projective_seventeen
      q.num q.den q.reduced hzero
  · exact primitive_reduced_ne_zero_of_mod 7 (by decide) 1 projective_seven_middle
      q.num q.den q.reduced hzero
  · exact primitive_reduced_ne_zero_of_mod 7 (by decide) 2 projective_seven_last
      q.num q.den q.reduced hzero

/-- The first residual has exactly the boundary root 4. The other
two have no rational roots at all. -/
theorem rational_residual_zero_iff (q : ℚ) (i : Fin 3) :
    residual q i = 0 ↔ i = 0 ∧ q = 4 := by
  rw [residual_factor]
  have hn := reduced_nonzero q i
  rw [mul_eq_zero, or_iff_left hn]
  fin_cases i <;> simp [sub_eq_zero]

theorem quotient_abscissae_no_progression {q : ℚ} (hq : 4 < q) (i : Fin 3) :
    3*abscissa q i ≠ abscissa q 0 + abscissa q 1 + abscissa q 2 := by
  intro h
  have hden : denominator q ≠ 0 := by
    have h₀ : 0 < q-4 := by linarith
    have h₁ : 0 < q+4 := by linarith
    have h₂ : 0 < q+14 := by linarith
    unfold denominator
    apply ne_of_gt
    positivity
  have hz : residual q i / denominator q = 0 := by
    simp only [residual, sub_div, add_div, mul_div_assoc]
    change 3*abscissa q i - (abscissa q 0 + abscissa q 1 + abscissa q 2) = 0
    rw [h, sub_self]
  exact (ne_of_gt hq) ((rational_residual_zero_iff q i).mp
    ((div_eq_zero_iff.mp hz).resolve_right hden)).2

theorem quotient_doubles_no_progression {q a b d : ℚ} (hq : 4 < q)
    (ha : a^2 = q-4) (hb : b^2 = q+4) (hd : d^2 = q+14) (i : Fin 3) :
    let xs (j : Fin 3) := doubledX (area q) (seedX q j) (seedY q a b d j)
    3*xs i ≠ xs 0+xs 1+xs 2 := by
  simpa only [quotient_doubled_abscissae hq ha hb hd] using
    quotient_abscissae_no_progression hq i

/-- All three choices of middle term fail for the source sections. -/
theorem source_sections_no_progression {u v w : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w^2 = (u/v)^4+14*(u/v)^2+4) (i : Fin 3) :
    let xs (j : Fin 3) := doubledX (sourceArea u v) (sourceX u v j) (sourceY u v w j)
    3*xs i ≠ xs 0+xs 1+xs 2 := by
  let t := u/v
  let q := quotient t
  let a := t-2/t
  let b := t+2/t
  let d := w/t
  have ht : t ≠ 0 := div_ne_zero hu hv
  have hq : 4 < q := quotient_gt_four ht
  obtain ⟨ha, hb, hd⟩ := quotient_root_formulas ht hw
  have ha₀ : a ≠ 0 := by intro h; change a^2 = q-4 at ha; rw [h] at ha; linarith
  have hb₀ : b ≠ 0 := by intro h; change b^2 = q+4 at hb; rw [h] at hb; linarith
  have hd₀ : d ≠ 0 := by intro h; change d^2 = q+14 at hd; rw [h] at hd; linarith
  have h₂ : q+2 ≠ 0 := ne_of_gt (by linarith)
  have h₈ : q+8 ≠ 0 := ne_of_gt (by linarith)
  have hy (j : Fin 3) : seedY q a b d j ≠ 0 := by
    fin_cases j <;> simp [seedY, mul_eq_zero, ha₀, hb₀, hd₀, h₂, h₈]
  have hs : u*v ≠ 0 := mul_ne_zero hu hv
  obtain ⟨hc, hxy⟩ := source_sections_scale (w := w) hu hv
  have hscale (j : Fin 3) :
      doubledX (sourceArea u v) (sourceX u v j) (sourceY u v w j) = (u*v)^4*abscissa q j := by
    obtain ⟨hx, hys⟩ := hxy j
    rw [hc, hx, hys, doubled_abscissa_scale _ _ _ _ hs (hy j)]
    rw [quotient_doubled_abscissae hq ha hb hd j]
  dsimp only
  intro h
  simp only [hscale] at h
  exact quotient_abscissae_no_progression hq i (mul_left_cancel₀ (pow_ne_zero 4 hs)
    (by linear_combination h))

private def sampleX : Fin 3 → ℚ := ![-13968, 63948, -10512]
private def sampleY : Fin 3 → ℚ := ![-4742136, -12086172, 4220568]
private def sampleRoots : Fin 3 → Fin 3 → ℕ :=
  ![![584595, 885082, 263151], ![361174, 629055, 817443], ![849807, 123651, 675950]]

theorem sample_quotient_lift_and_nine_squares :
    quotient (1/2) = 65/4 ∧ (11/4 : ℚ)^2 = (1/2)^4+14*(1/2)^2+4 ∧
    16*area (65/4) = 42486 ∧ Function.Injective sampleY ∧
    (∀ i, sampleX i = 16*seedX (65/4) i ∧
      sampleY i = 64*seedY (65/4) (-7/2) (9/2) (11/2) i ∧
      OnCurve 42486 (sampleX i) (sampleY i) ∧ sampleY i ≠ 0) ∧
    (∀ i j, (sampleRoots i j : ℚ)^2 = (2772 : ℚ)^2 *
      board (doubledX 42486 (sampleX 0) (sampleY 0))
        (doubledX 42486 (sampleX 2) (sampleY 2))
        (doubledX 42486 (sampleX 1) (sampleY 1)) 42486 i j) ∧
    (∀ i j, 0 < sampleRoots i j) ∧ sampleRoots.Injective2 ∧
    (∀ i, ∑ j, (sampleRoots i j)^2 = 1194369909550) ∧
    (∀ j, ∑ i, (sampleRoots i j)^2 = 1194369909550) ∧
    (sampleRoots 0 0)^2+(sampleRoots 1 1)^2+(sampleRoots 2 2)^2 = 1194369909550 ∧
    (sampleRoots 0 2)^2+(sampleRoots 1 1)^2+(sampleRoots 2 0)^2 = 1187130579075 := by
  unfold OnCurve Function.Injective Function.Injective2
  decide +kernel

#print axioms rational_residual_zero_iff
#print axioms quotient_abscissae_no_progression
#print axioms quotient_doubles_no_progression
#print axioms source_sections_no_progression
#print axioms sample_quotient_lift_and_nine_squares

end MagicSquares.Witness.RankThree
