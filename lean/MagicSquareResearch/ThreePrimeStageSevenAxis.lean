import MagicSquareResearch.ThreePrimeStageSevenWords
import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! Last-row comparisons give the height caps for the EFC and EFE layouts. -/
namespace ThreePrimeResidual.StageSeven

open Audit StageTwo AuditStageOne

private theorem last_left {r : ℕ} {c : G} (Q : Component r c) (t : G) :
    diff Q.f (t*(star c)^2)= Q.f t^2 * Q.f (star c)^4 := by
  simp only [diff,star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,
    kill_square Q (by decide : 0<2),zero_mul,sub_zero]
  rw [←pow_mul]

private theorem last_right {r : ℕ} {c : G} (Q : Component r c) (t : G) :
    diff Q.f (t*c^2)= -(Q.f (star t)^2 * Q.f (star c)^4) := by
  simp only [diff,star_mul,star_pow,map_mul,map_pow,mul_pow,
    kill_square Q (by decide : 0<2),mul_zero,zero_sub]
  rw [←pow_mul, show (2:ℕ)*2=4 by decide, mul_comm]

private theorem last_balanced {r : ℕ} {c : G} (Q : Component r c) (t : G) :
    diff Q.f (t*(c*star c))=0 := by
  simp only [diff,star_mul,star_star,map_mul,mul_pow,Q.kill,mul_zero,zero_mul,sub_zero]

theorem axis_2398 (D : PrimeWords) (Q : Component D.r D.c)
    (L : D.LayoutAt Row.efc.name) : PM (Q.f ((star D.a)^8)) (Q.f (D.a^8)) := by
  let f := Q.f
  change Layout (offset (namedWord Row.efc.name D.a D.b D.c 0))
    (offset (namedWord Row.efc.name D.a D.b D.c 1))
    (offset (namedWord Row.efc.name D.a D.b D.c 2))
    (offset (namedWord Row.efc.name D.a D.b D.c 3)) at L
  rw [words_eq] at L
  have A0 : words .efc D.a D.b D.c 0=((star D.a)^4*(star D.b)^2)*(D.c*star D.c) := by
    simp [words]
    ring
  have A1 : words .efc D.a D.b D.c 1=((star D.a)^4*D.b^2)*(star D.c)^2 := by
    simp [words]
    ring
  have A3 : words .efc D.a D.b D.c 3=((star D.a)^4*(star D.b)^2)*D.c^2 := by
    simp [words]
    ring
  have H := layout_diff L f
  rw [A0,A1,A3,last_balanced Q,last_left Q,last_right Q] at H
  have R := (corner_zero H rfl).2
  let k := f D.b^4 * f (star D.c)^4
  have uk : IsUnit k := ((norm_units D.hr D.hq D.qr.symm D.nb f).1.pow 4).mul (Q.other.pow 4)
  apply pm_cancel uk
  rcases R with h|h
  · right
    simp only [star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h
  · left
    simp only [star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h

theorem axis_2484 (D : PrimeWords) (Q : Component D.r D.c)
    (L : D.LayoutAt Row.efe.name) : PM (Q.f ((star D.a)^8)) (Q.f (D.a^8)) := by
  let f := Q.f
  change Layout (offset (namedWord Row.efe.name D.a D.b D.c 0))
    (offset (namedWord Row.efe.name D.a D.b D.c 1))
    (offset (namedWord Row.efe.name D.a D.b D.c 2))
    (offset (namedWord Row.efe.name D.a D.b D.c 3)) at L
  rw [words_eq] at L
  have A0 : words .efe D.a D.b D.c 0=((star D.a)^4*(star D.b)^2)*(star D.c)^2 := by
    simp [words]
    ring
  have A1 : words .efe D.a D.b D.c 1=((star D.a)^4*D.b^2)*D.c^2 := by
    simp [words]
    ring
  have A3 : words .efe D.a D.b D.c 3=((star D.a)^4*D.b^2)*(D.c*star D.c) := by
    simp [words]
    ring
  have H := layout_diff L f
  rw [A0,A1,A3,last_balanced Q,last_left Q,last_right Q] at H
  have R := opposite_zero H (Or.inr rfl)
  let k := f (star D.b)^4 * f (star D.c)^4
  have uk : IsUnit k := ((norm_units D.hr D.hq D.qr.symm D.nb f).2.pow 4).mul (Q.other.pow 4)
  apply pm_cancel uk
  rcases R with h|h
  · right
    simp only [star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h
  · left
    simp only [star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul,k] at h ⊢
    linear_combination h

theorem power_axes {p : ℕ} (hp : p.Prime) (po : p%2=1)
    {a : G} (na : normZ a=p) (n : ℕ) (hn : 0<n) :
    ((a^n)^2).re≠0 ∧ ((a^n)^2).im≠0 := by
  obtain ⟨P⟩ := component hp po na
  simpa only [mul_one] using axes_of_factor hp P n hn (w:=1) (by simp)

theorem axis_height (D : PrimeWords) (Q : Component D.r D.c)
    (H : PM (Q.f ((star D.a)^8)) (Q.f (D.a^8))) : (D.r:ℤ)^2 ≤ 6*(D.p:ℤ)^2 := by
  have free : ¬ (D.r:ℤ) ∣ normZ (D.a^4) := by
    rw [normZ_pow,D.na]
    intro h
    have HD : D.r ∣ D.p^4 := by exact_mod_cast h
    exact D.pr.symm ((Nat.prime_dvd_prime_iff_eq D.hr D.hp).mp (D.hr.dvd_of_dvd_pow HD))
  have axes := power_axes D.hp D.po D.na 4 (by decide)
  have PP : PM (Q.f ((D.a^4)^2)) (Q.f (star ((D.a^4)^2))) := by
    simpa only [star_pow,←pow_mul,Nat.reduceMul] using pm_symm H
  have E := edge_height D.hr D.ro free axes (diff_coords D.hr D.ro Q.f PP)
  rw [normZ_pow,D.na] at E
  by_contra! h
  have H' := mul_self_le_mul_self (show (0:ℤ)≤6*(D.p:ℤ)^2 by positivity) h.le
  have pos : (0:ℤ)<D.p := by exact_mod_cast D.hp.pos
  nlinarith only [E,H',pow_pos pos 4]

end ThreePrimeResidual.StageSeven
