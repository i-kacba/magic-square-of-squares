import MagicSquareResearch.EdgeFourGlobalLift

/-! Integral Kummer data of the split cubic, before imposing the edge tests. -/

namespace MagicSquares.Witness.EdgeSieve

private theorem factor_class {z w y : ℤ} (hz : 0 < z) (he : y^2 = z*w) :
    ∃ d r : ℤ, 0 < d ∧ Squarefree d ∧ z = d*r^2 ∧ d ∣ w := by
  obtain ⟨d,r,h,hfree⟩ := Nat.sq_mul_squarefree z.natAbs
  have rep : z = (d : ℤ)*(r : ℤ)^2 := by
    have h' : (z.natAbs : ℤ) = (r : ℤ)^2*(d : ℤ) := by exact_mod_cast h.symm
    rw [Int.natAbs_of_nonneg hz.le, mul_comm] at h'
    exact h'
  have dp : 0 < (d : ℤ) := by
    by_contra! h
    rw [rep] at hz
    exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).not_gt hz
  have sf : Squarefree (d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hfree)
  have rn : (r : ℚ) ≠ 0 := by
    have rn' : r ≠ 0 := by
      intro hr
      simp [hr] at rep
      omega
    exact_mod_cast rn'
  have hsq : IsSquare ((d : ℤ)*w) := by
    apply Rat.isSquare_intCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(y : ℚ)/r, ?_⟩
    rw [rep] at he
    have e : (y : ℚ)^2 = (d : ℚ)*(r : ℚ)^2*(w : ℚ) := by exact_mod_cast he
    push_cast
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ rn)).mpr
    linear_combination -e
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hd : (d : ℤ) ∣ s := (sf.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    (hs ▸ dvd_mul_right (d : ℤ) w)
  obtain ⟨q,hq⟩ := hd
  refine ⟨d, r, dp, sf, rep, q^2, ?_⟩
  apply mul_left_cancel₀ dp.ne' (a := (d : ℤ))
  rw [hq] at hs
  linear_combination hs

private theorem root_class {z n y a b : ℤ} (hz : 0 < z) (cp : IsCoprime z n)
    (he : y^2 = z*(n*(z+a*n)*(z+b*n))) :
    ∃ d r : ℤ, 0 < d ∧ Squarefree d ∧ d ∣ a*b ∧ z = d*r^2 := by
  obtain ⟨d,r,dp,sf,h,hd⟩ := factor_class hz he
  have cd := cp.mono (show d ∣ z from ⟨r^2,h⟩) (dvd_refl n)
  have hdiff : d ∣ n*(z+a*n)*(z+b*n) - a*b*n^3 := by
    exact ⟨r^2*n*(z + (a+b)*n), by linear_combination n*(z+(a+b)*n)*h⟩
  have hg : d ∣ a*b*n^3 := by
    have hsub := dvd_sub hd hdiff
    have eq : n*(z+a*n)*(z+b*n) - (n*(z+a*n)*(z+b*n) - a*b*n^3) = a*b*n^3 := by ring
    rwa [eq] at hsub
  exact ⟨d,r,dp,sf,cd.pow_right.dvd_of_dvd_mul_right hg,h⟩

theorem cubic_profile {m n y : ℤ} (hm : 0 < m) (hn : 0 < n) (cp : IsCoprime m n)
    (he : y^2 = cubic m n) :
    ∃ (d₀ d₁ d₂ s r₀ r₁ r₂ : ℤ),
      0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ d₀ ∣ 3927 ∧ d₁ ∣ 510 ∧ d₂ ∣ 2310 ∧
      IsSquare (d₀*d₁*d₂) ∧ n = s^2 ∧ m = d₀*r₀^2 ∧
      m+51*n = d₁*r₁^2 ∧ m+4851*n = d₂*r₂^2 := by
  have cp₁ := cp.add_mul_right_left 51
  have cp₂ := cp.add_mul_right_left 4851
  unfold cubic at he
  obtain ⟨ds,s,hds,_,hnr,hs⟩ := factor_class hn (by linear_combination he :
    y^2 = n*(m*(m+51*n)*(m+4851*n)))
  have cd : IsCoprime ds (m*(m+51*n)*(m+4851*n)) :=
    (cp.symm.mul_right cp₁.symm |>.mul_right cp₂.symm).mono ⟨s^2,hnr⟩ (dvd_refl _)
  have hone : ds ∣ 1 := cd.dvd_of_dvd_mul_right (by simpa only [one_mul] using hs)
  have ds1 : ds = 1 := by
    have h := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hone
    omega
  have ns : n = s^2 := by simpa [ds1] using hnr
  obtain ⟨d₀,r₀,p₀,f₀,h₀,e₀⟩ := root_class (n := n) (y := y) hm cp (a := 51) (b := 4851)
    (by linear_combination he)
  obtain ⟨d₁,r₁,p₁,f₁,h₁,e₁⟩ := root_class (n := n) (y := y) (z := m+51*n) (by positivity) cp₁
    (a := -51) (b := 4800) (by linear_combination he)
  obtain ⟨d₂,r₂,p₂,f₂,h₂,e₂⟩ := root_class (n := n) (y := y) (z := m+4851*n) (by positivity) cp₂
    (a := -4851) (b := -4800) (by linear_combination he)
  have cpow {d a b c : ℤ} (f : Squarefree d) (h : d ∣ a*b) (hc : a*b ∣ c^6) : d ∣ c :=
    (f.dvd_pow_iff_dvd (by decide : (6 : ℕ) ≠ 0)).mp (h.trans hc)
  refine ⟨d₀,d₁,d₂,s,r₀,r₁,r₂,p₀,p₁,p₂,
    cpow f₀ h₀ (by decide),cpow f₁ h₁ (by decide),cpow f₂ h₂ (by decide),?_,ns,e₀,e₁,e₂⟩
  apply Rat.isSquare_intCast_iff.mp
  apply (isSquare_iff_exists_sq _).mpr
  have sn : (s : ℚ) ≠ 0 := by
    have hh : s ≠ 0 := by
      intro h; rw [h] at ns; simp at ns; omega
    exact_mod_cast hh
  have r₀n : (r₀ : ℚ) ≠ 0 := by
    have hh : r₀ ≠ 0 := by
      intro h; rw [h] at e₀; simp at e₀; omega
    exact_mod_cast hh
  have r₁n : (r₁ : ℚ) ≠ 0 := by
    have hh : r₁ ≠ 0 := by
      intro h; rw [h] at e₁; simp at e₁; linarith
    exact_mod_cast hh
  have r₂n : (r₂ : ℚ) ≠ 0 := by
    have hh : r₂ ≠ 0 := by
      intro h; rw [h] at e₂; simp at e₂; linarith
    exact_mod_cast hh
  refine ⟨(y : ℚ)/((s : ℚ)*(r₀ : ℚ)*(r₁ : ℚ)*(r₂ : ℚ)), ?_⟩
  have hprod : y^2 = s^2*(d₀*r₀^2)*(d₁*r₁^2)*(d₂*r₂^2) := by
    rw [← e₁, ← e₂, ← e₀, ← ns, he]
  have hprod' : (y : ℚ)^2 =
      (s : ℚ)^2*((d₀ : ℚ)*(r₀ : ℚ)^2)*((d₁ : ℚ)*(r₁ : ℚ)^2)*((d₂ : ℚ)*(r₂ : ℚ)^2) := by
    exact_mod_cast hprod
  push_cast
  field_simp
  linear_combination -hprod'

#print axioms cubic_profile

end MagicSquares.Witness.EdgeSieve
