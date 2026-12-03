import MagicSquareResearch.EdgeFinitePoleFullCriterion
import MagicSquareResearch.EdgeFinitePrimeMinima

/-! Exact prime thresholds for the full good finite disks. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

def finitePoleFullMinimum (j : Fin 3) : ℕ := ![3049,19441,12289] j

private def fullPowerTests (p : ℕ) (j : Fin 3) (extra : ℤ) : Prop :=
  let m := (p:ℤ)
  let a := (finitePoleQuarticCoeff j:ℤ)
  let e := (p-1)/4
  let f := (p-1)/2
  (finitePoleLeftValue j (0:ℤ))^e%m=a^e%m ∧
  (finitePoleRightValue j (0:ℤ))^e%m=a^e%m ∧
  (finitePhysicalClass (K := ℤ) j)^f%m=1%m ∧ extra^f%m=1%m

private instance (p : ℕ) (j : Fin 3) (a : ℤ) : Decidable (fullPowerTests p j a) := by
  unfold fullPowerTests
  infer_instance

private theorem full_passes {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (good : (39270:ZMod p) ≠ 0) {j : Fin 3} (h : FinitePoleAdmissible p j)
    {extra : ℤ} (u : (extra:ZMod p) ≠ 0) (s : IsSquare (extra:ZMod p)) :
    fullPowerTests p j extra := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two : 2*((p-1)/2)=p-1 := by omega
  have four : 4*((p-1)/4)=p-1 := by omega
  have reduce {u v : ℤ} (e : (u:ZMod p)=v) : u%(p:ℤ)=v%(p:ℤ) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp e
  have fourth {b : ℤ} {r : ZMod p} (hr : r ≠ 0)
      (e : (finitePoleQuarticCoeff j:ZMod p)*r^4=(b:ZMod p)) :
      b^((p-1)/4)%(p:ℤ)=(finitePoleQuarticCoeff j:ℤ)^((p-1)/4)%(p:ℤ) := by
    apply reduce
    push_cast
    rw [←e,mul_pow,←pow_mul,four,ZMod.pow_card_sub_one_eq_one hr,mul_one]
  have sq {z : ℤ} (z0 : (z:ZMod p) ≠ 0) (s : IsSquare (z:ZMod p)) :
      z^((p-1)/2)%(p:ℤ)=1%(p:ℤ) := by
    obtain ⟨r,er⟩ := s.exists_sq
    have r0 : r ≠ 0 := fun iz => z0 (by simp [er,iz])
    apply reduce
    push_cast
    rw [er,←pow_mul,two,ZMod.pow_card_sub_one_eq_one r0]
  have eL : ((finitePoleLeftValue j (0:ℤ):ℤ):ZMod p)=finitePoleLeftValue j 0 := by
    fin_cases j <;> norm_num [finitePoleLeftValue]
  have eR : ((finitePoleRightValue j (0:ℤ):ℤ):ZMod p)=finitePoleRightValue j 0 := by
    fin_cases j <;> norm_num [finitePoleRightValue]
  have eP : ((finitePhysicalClass (K := ℤ) j : ℤ):ZMod p)=finitePhysicalClass j := by
    fin_cases j <;> norm_num [finitePhysicalClass]
  have p0 : (finitePhysicalClass (K := ZMod p) j) ≠ 0 := by
    fin_cases j
    · exact finite_full_unit (n := 105) (k := 1) good (by decide)
    · exact finite_full_unit (n := 385) (k := 1) good (by decide)
    · exact finite_full_unit (n := 1785) (k := 1) good (by decide)
  obtain ⟨b,c,hb,hc,eb,ec⟩ := h.quartics
  exact ⟨fourth hb (eb.trans eL.symm),fourth hc (ec.trans eR.symm),
    sq (by rw [eP]; exact p0) (by rw [eP]; exact h.physical),sq u s⟩

private theorem prime_coprime_factorial {p : ℕ} (hp : p.Prime) (large : 139<p) :
    p.Coprime (Nat.factorial 139) :=
  hp.coprime_iff_not_dvd.mpr (fun d => Nat.not_le_of_lt large (hp.dvd_factorial.mp d))

private def eliminates (p : ℕ) (j : Fin 3) (extra : ℤ) : Prop :=
    p.Coprime (Nat.factorial 139) → ¬ fullPowerTests p j extra

private instance (p : ℕ) (j : Fin 3) (extra : ℤ) : Decidable (eliminates p j extra) := by
  unfold eliminates
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem tableB (block : Fin 25) : ∀ i : Fin 75,
    eliminates (4441+8*(75*block.val+i.val)) 1 14 := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem tableC (block : Fin 22) : ∀ i : Fin 52,
    eliminates (3137+8*(52*block.val+i.val)) 2 (-6) := by
  fin_cases block <;> decide +kernel

/-- Among good primes congruent to one modulo eight, no smaller prime
supports the full criterion in its specified disk. -/
theorem finite_pole_full_minimum {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (good : (39270:ZMod p) ≠ 0) (j : Fin 3) (h : FinitePoleAdmissible p j) :
    finitePoleFullMinimum j ≤ p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have H := FinitePole.finite_prime_minima hp h8
  have sn : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨b,c,_,_,eb,ec⟩ := h.quartics
  fin_cases j
  · have pair : FourthPair p 5 3 5 63 := by
      exact ⟨b,c,by simpa [finitePoleQuarticCoeff,finitePoleLeftValue] using eb,
        by simpa [finitePoleQuarticCoeff,finitePoleRightValue] using ec⟩
    have s := (sn.mul (IsSquare.sq (3:ZMod p))).mul h.physical
    have s' : IsSquare (-945:ZMod p) := by
      change IsSquare ((-1:ZMod p)*3^2*105) at s
      rwa [show (-1:ZMod p)*3^2*105=(-945) by norm_num] at s
    exact H.1 pair s'
  · have pair : FourthPair p 77 (-3) 77 960 := by
      exact ⟨b,c,by simpa [finitePoleQuarticCoeff,finitePoleLeftValue] using eb,
        by simpa [finitePoleQuarticCoeff,finitePoleRightValue] using ec⟩
    have s := sn.mul h.physical
    have s' : IsSquare (-385:ZMod p) := by
      change IsSquare ((-1:ZMod p)*385) at s
      rwa [show (-1:ZMod p)*385=(-385) by norm_num] at s
    have lower := H.2.1 pair s'
    change 19441 ≤ p
    by_contra! hsmall
    let k := (p-4441)/8
    let block : Fin 25 := ⟨k/75,by dsimp [k]; omega⟩
    let i : Fin 75 := ⟨k%75,Nat.mod_lt _ (by decide)⟩
    have e : 4441+8*(75*block.val+i.val)=p := by dsimp [block,i,k]; omega
    have tab := tableB block i
    rw [e] at tab
    have n14 : ((14:ℤ):ZMod p) ≠ 0 := by
      simpa using (show (14:ZMod p)≠0 from finite_full_unit (n := 14) (k := 1) good (by decide))
    exact tab (prime_coprime_factorial hp (by omega))
      (full_passes hp h8 good h n14 (by simpa [finitePoleClass] using h.factors 1))
  · have pair : FourthPair p 17 (-63) 17 (-960) := by
      exact ⟨b,c,by simpa [finitePoleQuarticCoeff,finitePoleLeftValue] using eb,
        by simpa [finitePoleQuarticCoeff,finitePoleRightValue] using ec⟩
    have lower := H.2.2 pair h.physical
    change 12289 ≤ p
    by_contra! hsmall
    let k := (p-3137)/8
    let block : Fin 22 := ⟨k/52,by dsimp [k]; omega⟩
    let i : Fin 52 := ⟨k%52,Nat.mod_lt _ (by decide)⟩
    have e : 3137+8*(52*block.val+i.val)=p := by dsimp [block,i,k]; omega
    have tab := tableC block i
    rw [e] at tab
    have n6 : ((-6:ℤ):ZMod p) ≠ 0 := by
      simpa using neg_ne_zero.mpr (finite_full_unit (n := 6) (k := 1) good (by decide))
    exact tab (prime_coprime_factorial hp (by omega))
      (full_passes hp h8 good h n6 (by simpa [finitePoleClass] using h.factors 2))

theorem finite_pole_full_minimum_of_reduced {v t y R S U : ℚ}
    (lo : -25<v) (hi : v<25) (six : SixSquares v) (nc : v^2≠576)
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (hcoef : ¬p∣6545) (j : Fin 3)
    (hj : p ∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] j)) :
    finitePoleFullMinimum j ≤ p :=
  finite_pole_full_minimum hp h8 (finite_pole_good_of_mod_eight hp h8 hcoef) j
    (finite_pole_admissible_of_reduced lo hi six nc h ht q hp h8 hcoef j hj)

#print axioms finite_pole_full_minimum
#print axioms finite_pole_full_minimum_of_reduced

end MagicSquares.Witness.EdgeSieve
