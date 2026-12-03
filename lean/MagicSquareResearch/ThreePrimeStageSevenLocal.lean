import MagicSquareResearch.ThreePrimeStageSevenArithmetic
import MagicSquareResearch.ThreePrimeStageSevenSkew
import MagicSquareResearch.ThreePrimeStageSevenAxis
import MagicSquareResearch.ThreePrimeLowerPairHeight

/-! Exclusion of the three exact stage-seven layouts. -/
namespace ThreePrimeResidual.StageSeven

open Audit AuditStageOne StageTwo Physical

theorem excluded_2398 (D : PrimeWords) (L : D.LayoutAt Row.efc.name) : False := by
  obtain ⟨P⟩ := component D.hp D.po D.na
  obtain ⟨Q⟩ := component D.hr D.ro D.nc
  have p5 : 5≤D.p := by exact_mod_cast D.floor_p
  have ro : Odd (D.r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr D.ro
  have N : normZ ((star D.c)^2)=(D.r:ℤ)^2 := by rw [normZ_pow,normZ_star,D.nc]
  have ax := power_axes D.hr D.ro ((normZ_star _).trans D.nc) 1 (by decide)
  simp only [pow_one] at ax
  exact no_small_skew_component D.hp p5 D.po P.f ro N ax (skew_2398 D P L)
    (axis_height D Q (axis_2398 D Q L))

theorem excluded_2439 (D : PrimeWords) (L : D.LayoutAt Row.eff.name) : False := by
  obtain ⟨P⟩ := component D.hp D.po D.na
  have p5 : 5≤D.p := by exact_mod_cast D.floor_p
  have qo : Odd (D.q:ℤ) := by exact_mod_cast Nat.odd_iff.mpr D.qo
  have N : normZ (D.b^4)=((D.q:ℤ)^2)^2 := by rw [normZ_pow,D.nb,←pow_mul]
  have ax := power_axes D.hq D.qo D.nb 2 (by decide)
  simp only [←pow_mul,Nat.reduceMul] at ax
  have A := aligned_lower_quotient D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc
    (name:=Row.eff.name) 1 false false (by decide +kernel) L
  have B := lower_pair_height D.hp D.hq D.hr D.qr D.po D.qo D.ro D.na D.nb D.nc
    (name:=Row.eff.name) (o:=3) (opposite:=false) (by decide +kernel)
    (fun j => named_offset_ne_zero Row.eff.name j D.hp D.hq D.hr D.pq D.pr D.qr D.po
      D.na D.nb D.nc) L
  norm_num [K,mul_pow] at A B
  have qpos : (0:ℤ) < D.q := by exact_mod_cast D.hq.pos
  have AA := mul_lt_mul_of_pos_right A (sq_pos_of_pos qpos)
  have BB := mul_lt_mul_of_pos_left B (show (0:ℤ)<2 by decide)
  have h : ((D.q:ℤ)^2)^2 ≤ 6*(D.p:ℤ)^2 := by
    have e : (D.p:ℤ)^2*((D.q:ℤ)^2)^2 < (D.p:ℤ)^2*(6*(D.p:ℤ)^2) := by nlinarith only [AA,BB]
    exact (lt_of_mul_lt_mul_left e (sq_nonneg _)).le
  exact no_small_skew_component D.hp p5 D.po P.f qo.pow N ax (skew_2439 D P L) h

theorem excluded_2484 (D : PrimeWords) (L : D.LayoutAt Row.efe.name) : False := by
  obtain ⟨P⟩ := component D.hp D.po D.na
  obtain ⟨Q⟩ := component D.hr D.ro D.nc
  have p5 : 5≤D.p := by exact_mod_cast D.floor_p
  have ro : Odd (D.r:ℤ) := by exact_mod_cast Nat.odd_iff.mpr D.ro
  have N : normZ (D.c^2)=(D.r:ℤ)^2 := by rw [normZ_pow,D.nc]
  have ax := power_axes D.hr D.ro D.nc 1 (by decide)
  simp only [pow_one] at ax
  exact no_small_skew_component D.hp p5 D.po P.f ro N ax (skew_2484 D P L)
    (axis_height D Q (axis_2484 D Q L))

#print axioms excluded_2398
#print axioms excluded_2439
#print axioms excluded_2484
end ThreePrimeResidual.StageSeven

