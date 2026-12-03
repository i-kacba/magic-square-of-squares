import MagicSquareResearch.ThreePrimeStageSevenWords
import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! The intermediate first-row words give a skew relation modulo the first prime squared. -/
namespace ThreePrimeResidual.StageSeven

open Audit StageTwo

private theorem twice_of_middle_zero {R : Type*} [CommRing R] {a b d : R}
    (h : Layout a b 0 d) : PM d (2*a) ∧ PM d (2*b) := by
  obtain ⟨u,v,hu,hv,hz,hd⟩ := h
  have H : u+v=0 := by
    rcases hz with h|h
    · exact h.symm
    · exact neg_eq_zero.mp h.symm
  have U : u-v = 2*u := by linear_combination -H
  have V : u-v = -(2*v) := by linear_combination H
  constructor
  · rw [U] at hd
    rcases hu with hu|hu
    · simpa [hu] using hd
    · rcases hd with hd|hd
      · exact Or.inr (by simpa [hu] using hd)
      · exact Or.inl (by simpa [hu] using hd)
  · rw [V] at hd
    rcases hv with hv|hv
    · rcases hd with hd|hd
      · exact Or.inr (by simpa [hv] using hd)
      · exact Or.inl (by simpa [hv] using hd)
    · rcases hd with hd|hd
      · exact Or.inl (by simpa [hv] using hd)
      · exact Or.inr (by simpa [hv] using hd)

private theorem first_extreme {p : ℕ} {a : G} (P : Component p a) (t : G) :
    diff P.f ((star a)^4*t) = P.f (star a)^8*P.f t^2 := by
  simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,
    kill_square P (by decide : 0<4),mul_zero,sub_zero]
  rw [←pow_mul]

private theorem first_middle {p : ℕ} {a : G} (P : Component p a) (t : G) :
    diff P.f ((a*(star a)^3)*t) = 0 := by
  simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,
    P.kill,kill_square P (by decide : 0<3),zero_mul,mul_zero,sub_zero]

theorem skew_2398 (D : PrimeWords) (P : Component D.p D.a)
    (L : D.LayoutAt Row.efc.name) :
    PM (P.f (star ((star D.c)^2))) (2*P.f ((star D.c)^2)) := by
  let f := P.f
  change Layout (offset (namedWord Row.efc.name D.a D.b D.c 0))
    (offset (namedWord Row.efc.name D.a D.b D.c 1))
    (offset (namedWord Row.efc.name D.a D.b D.c 2))
    (offset (namedWord Row.efc.name D.a D.b D.c 3)) at L
  rw [words_eq] at L
  have R := twice_of_middle_zero (by
    have H := layout_diff L f
    change Layout (diff f ((star D.a)^4*((star D.b)^2*(D.c*star D.c))))
      (diff f ((star D.a)^4*(D.b^2*(star D.c)^2)))
      (diff f ((D.a*(star D.a)^3)*(D.b^2*D.c^2)))
      (diff f ((star D.a)^4*((star D.b)^2*D.c^2))) at H
    rw [first_middle P, first_extreme P, first_extreme P, first_extreme P] at H
    exact H)
  let k := f (star D.a)^8 * f (star D.b)^4 * f D.c^2
  have uk : IsUnit k :=
    ((P.other.pow 8).mul ((norm_units D.hp D.hq D.pq D.nb f).2.pow 4)).mul
      ((norm_units D.hp D.hr D.pr D.nc f).1.pow 2)
  apply pm_cancel uk
  rcases R.1 with h|h
  · left
    simp only [star_pow,star_star,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h
  · right
    simp only [star_pow,star_star,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h

theorem skew_2439 (D : PrimeWords) (P : Component D.p D.a)
    (L : D.LayoutAt Row.eff.name) :
    PM (P.f (star (D.b^4))) (2*P.f (D.b^4)) := by
  let f := P.f
  change Layout (offset (namedWord Row.eff.name D.a D.b D.c 0))
    (offset (namedWord Row.eff.name D.a D.b D.c 1))
    (offset (namedWord Row.eff.name D.a D.b D.c 2))
    (offset (namedWord Row.eff.name D.a D.b D.c 3)) at L
  rw [words_eq] at L
  have R := twice_of_middle_zero (by
    have H := layout_diff L f
    change Layout (diff f ((star D.a)^4*((star D.b)^2*(star D.c)^2)))
      (diff f ((star D.a)^4*(D.b^2*D.c^2)))
      (diff f ((D.a*(star D.a)^3)*((star D.b)^2*(star D.c)^2)))
      (diff f ((star D.a)^4*((star D.b)^2*D.c^2))) at H
    rw [first_middle P, first_extreme P, first_extreme P, first_extreme P] at H
    exact H)
  let k := f (star D.a)^8 * f D.c^4
  have uk : IsUnit k :=
    (P.other.pow 8).mul ((norm_units D.hp D.hr D.pr D.nc f).1.pow 4)
  apply pm_cancel uk
  rcases R.2 with h|h
  · left
    simp only [star_pow,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h
  · right
    simp only [star_pow,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h

theorem skew_2484 (D : PrimeWords) (P : Component D.p D.a)
    (L : D.LayoutAt Row.efe.name) :
    PM (P.f (star (D.c^2))) (2*P.f (D.c^2)) := by
  let f := P.f
  change Layout (offset (namedWord Row.efe.name D.a D.b D.c 0))
    (offset (namedWord Row.efe.name D.a D.b D.c 1))
    (offset (namedWord Row.efe.name D.a D.b D.c 2))
    (offset (namedWord Row.efe.name D.a D.b D.c 3)) at L
  rw [words_eq] at L
  have R := twice_of_middle_zero (by
    have H := layout_diff L f
    change Layout (diff f ((star D.a)^4*((star D.b)^2*(star D.c)^2)))
      (diff f ((star D.a)^4*(D.b^2*D.c^2)))
      (diff f ((D.a*(star D.a)^3)*((star D.b)^2*D.c^2)))
      (diff f ((star D.a)^4*(D.b^2*(D.c*star D.c)))) at H
    rw [first_middle P, first_extreme P, first_extreme P, first_extreme P] at H
    exact H)
  let k := f (star D.a)^8 * f D.b^4 * f D.c^2
  have uk : IsUnit k :=
    ((P.other.pow 8).mul ((norm_units D.hp D.hq D.pq D.nb f).1.pow 4)).mul
      ((norm_units D.hp D.hr D.pr D.nc f).1.pow 2)
  apply pm_cancel uk
  rcases R.2 with h|h
  · left
    simp only [star_pow,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h
  · right
    simp only [star_pow,map_pow,map_mul,mul_pow,f,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h

end ThreePrimeResidual.StageSeven
