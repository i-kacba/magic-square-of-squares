import MagicSquareResearch.PairedCircles

/-! Four linear square conditions and two individual lifting conditions on
a fiber with its first circle point fixed. -/
namespace MagicSquareCircleFiber
open MagicSquareCoupled

private theorem lift_pair {u k : ℚ} (large : 0 < 1+k) (prod : k^2=1-u^2) :
    corners u ↔ IsSquare (2*(1+k)) := by
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨l,el⟩ := hl.exists_sq
    obtain ⟨r,er⟩ := hr.exists_sq
    have ep : (l*r)^2=k^2 := by rw [mul_pow,← el,← er,prod]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ep with h | h
    · exact ⟨l+r,by linear_combination el+er-2*h⟩
    · exact ⟨l-r,by linear_combination el+er+2*h⟩
  · intro test
    obtain ⟨s,es⟩ := test.exists_sq
    have nz : s ≠ 0 := by intro ez; rw [ez] at es; nlinarith
    constructor
    · refine ⟨(1-u+k)/s,?_⟩
      field_simp [nz]
      linear_combination -(1-u)*es-prod
    · refine ⟨(1+u+k)/s,?_⟩
      field_simp [nz]
      linear_combination -(1+u)*es-prod

theorem fiber_tests {a b h z w : ℚ} (hp : 0<h)
    (first : a^2+b^2=h^2) (second : z^2+w^2=1)
    (positive : 0<1-(a*z/h)^2 ∧ 0<1-(b*w/h)^2) :
    (corners (a*z/h) ∧ corners (b*w/h)) ↔
      ∃ r s : ℚ, 0<r ∧ 0<s ∧
        r^2=h^2-a^2*z^2 ∧ s^2=a^2+b^2*z^2 ∧
        IsSquare (2*(1+r/h)) ∧ IsSquare (2*(1+s/h)) := by
  have ident : a^2+b^2*z^2=h^2-b^2*w^2 := by linear_combination first+b^2*second
  have extract (q : ℚ) (pos : 0<1-q^2) (co : corners q) :
      ∃ k : ℚ, 0<k ∧ k^2=1-q^2 ∧ IsSquare (2*(1+k)) := by
    obtain ⟨l,el⟩ := (co.1.mul co.2).exists_sq
    have ep : l^2=1-q^2 := by rw [← el]; ring
    have nz : l ≠ 0 := by intro eq; rw [eq] at ep; nlinarith
    have ea : |l|^2=1-q^2 := by simpa using ep
    exact ⟨|l|,abs_pos.mpr nz,ea,(lift_pair (by positivity) ea).mp co⟩
  have trans (q k l : ℚ) (eq : k^2=1-(q/h)^2) (el : l=h*k) : l^2=h^2-q^2 := by
    rw [el,mul_pow,eq]
    field_simp
  have back (q r : ℚ) (hr : 0<r) (eq : r^2=h^2-q^2) :
      corners (q/h) ↔ IsSquare (2*(1+r/h)) := by
    apply lift_pair (by positivity)
    rw [div_pow,eq,div_pow]; field_simp
  constructor
  · rintro ⟨cu,cv⟩
    obtain ⟨r,pr,er,tr⟩ := extract _ positive.1 cu
    obtain ⟨s,ps,es,ts⟩ := extract _ positive.2 cv
    refine ⟨h*r,h*s,mul_pos hp pr,mul_pos hp ps,?_,?_,?_,?_⟩
    · simpa [mul_pow] using trans _ _ _ er rfl
    · rw [ident]; simpa [mul_pow] using trans _ _ _ es rfl
    · simpa [hp.ne'] using tr
    · simpa [hp.ne'] using ts
  · rintro ⟨r,s,pr,ps,er,es,tr,ts⟩
    rw [ident] at es
    exact ⟨(back _ _ pr (by simpa [mul_pow] using er)).mpr tr,
      (back _ _ ps (by simpa [mul_pow] using es)).mpr ts⟩

#print axioms fiber_tests
end MagicSquareCircleFiber
