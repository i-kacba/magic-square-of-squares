import MagicSquareResearch.ThreePrimeStageTwoInputs
import MagicSquareResearch.ThreePrimeLowerPairHeight
import MagicSquareResearch.ThreePrimeContentCensus

/-! The two composite heights and the first-row edge comparisons needed at stage three. -/
namespace ThreePrimeResidual.StageThree

open Audit AuditStageOne Physical StageTwo

theorem lower_content {name : String} (D : PrimeWords) (L : D.LayoutAt name)
    {o : Fin 4} (corner : o.val < 2) {opposite : Bool} (pairs : alignedLower name o opposite) :
    (D.q:ℤ)^2*(D.r:ℤ)^2 < 2*(D.p:ℤ)^4 := by
  have H := lower_pair_height D.hp D.hq D.hr D.qr D.po D.qo D.ro D.na D.nb D.nc pairs
    (fun j => named_offset_ne_zero name j D.hp D.hq D.hr D.pq D.pr D.qr D.po D.na D.nb D.nc) L
  rw [if_pos corner,mul_pow] at H
  exact H

theorem first_middle_content {name : String} (D : PrimeWords) (L : D.LayoutAt name)
    (o : Fin 4) (qSide : Bool)
    (pExp : 4 ≤ ContentCensus.minimumExponent name 0 o (fun _ => false) true)
    (qExp : 2 ≤ ContentCensus.minimumExponent name 1 o (fun _ => false) qSide) :
    (D.p:ℤ)^4*(D.q:ℤ)^2 < K o*(D.r:ℤ)^2 := by
  have H := ContentCensus.named_exponent_bound D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro D.na D.nb D.nc L
    o (fun _ => false) true qSide false 4 2 0 pExp qExp (Nat.zero_le _)
  rw [pow_zero,mul_one] at H
  have pp := D.floor_p
  have qq := D.floor_q
  apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^4*(D.q:ℤ)^2) _ (by positivity)
  linear_combination H

private def common (D : PrimeWords) (single : Bool) : G :=
  (star D.a)^4*(if single then (star D.b)^2 else star D.c)

private def residual (D : PrimeWords) (single : Bool) : G :=
  if single then (star D.c)^2 else (star D.b)^2*D.c

/-- After aligning the two first-row corner factors, the residual norm is
r² in the two EFF signatures and q²r in the EFC signature. -/
theorem first_edge {name : String} (D : PrimeWords) (L : D.LayoutAt name) (single : Bool)
    (marker : namedWeights name 0 2 = -1)
    (left : namedWord name D.a D.b D.c 0 = common D single * residual D single)
    (right : namedWord name D.a D.b D.c 1 = common D single * star (residual D single)) :
    (D.p:ℤ)^4 < 2*(if single then (D.r:ℤ)^2 else (D.q:ℤ)^2*(D.r:ℤ)) := by
  obtain ⟨A⟩ := component D.hp D.po D.na
  let f := A.f
  have n2 : f D.a^2=0 := A.kill
  have n3 : f D.a^3=0 := by
    calc f D.a^3 = f D.a^2 * f D.a := pow_succ _ 2
         _ = 0 := by rw [n2,zero_mul]
  have n4 : f D.a^4=0 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,n2] <;> norm_num
  have ex : diff f (namedWord name D.a D.b D.c 2)=0 := by
    rw [namedWord,marker]
    norm_num [factor,Int.toNat,diff,star_mul,star_pow,map_mul,map_pow,mul_pow,n2,n3]
  have ua : IsUnit (f (star D.a)) := A.other
  have ub := norm_units D.hp D.hq D.pq D.nb f
  have uc := norm_units D.hp D.hr D.pr D.nc f
  have U : IsUnit (f (common D single)) := by
    cases single
    · simpa [common] using (ua.pow 4).mul uc.2
    · simpa [common] using (ua.pow 4).mul (ub.2.pow 2)
  have kill : f (star (common D single))^2 = 0 := by
    cases single <;> simp [common,star_mul,star_pow,map_mul,map_pow,n4]
  have N : normZ (residual D single) =
      if single then (D.r:ℤ)^2 else (D.q:ℤ)^2*(D.r:ℤ) := by
    cases single <;> simp [residual,normZ_mul,normZ_pow,normZ_star,D.nb,D.nc]
  have free : ¬ (D.p:ℤ) ∣ normZ (residual D single) := by
    have nd {s : ℕ} (hs : s.Prime) (ne : D.p≠s) :
        ¬D.p ∣ s := fun d => ne ((Nat.prime_dvd_prime_iff_eq D.hp hs).mp d)
    rw [N]
    cases single
    · change ¬ (D.p:ℤ) ∣ (D.q:ℤ)^2*(D.r:ℤ)
      intro h
      have hd : D.p ∣ D.q^2*D.r := by exact_mod_cast h
      exact (D.hp.dvd_mul.mp hd).elim (fun dq => nd D.hq D.pq (D.hp.dvd_of_dvd_pow dq)) (nd D.hr D.pr)
    · change ¬ (D.p:ℤ) ∣ (D.r:ℤ)^2
      intro h
      have hd : D.p ∣ D.r^2 := by exact_mod_cast h
      exact nd D.hr D.pr (D.hp.dvd_of_dvd_pow hd)
  have axes : ((residual D single)^2).re≠0 ∧ ((residual D single)^2).im≠0 := by
    cases single
    · have nb : normZ (star D.b)=D.q := (normZ_star _).trans D.nb
      obtain ⟨B⟩ := component D.hq D.qo nb
      exact axes_of_factor D.hq B 2 (by decide)
        (norm_units D.hq D.hr D.qr D.nc B.f).2
    · have nc : normZ (star D.c)=D.r := (normZ_star _).trans D.nc
      obtain ⟨C⟩ := component D.hr D.ro nc
      simpa [residual] using
        (axes_of_factor D.hr C 2 (by decide) (w:=1) (by simp))
  have H := edge_bound D.hp D.po f L (Or.inl left) (Or.inl right) (Or.inl ex) kill U free axes
  rw [N] at H
  exact H

#print axioms lower_content
#print axioms first_middle_content
#print axioms first_edge

end ThreePrimeResidual.StageThree

