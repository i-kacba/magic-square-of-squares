import MagicSquareResearch.EdgePoleNumeratorPrimes

/-! Exact coefficient-prime exceptions for the finite poles. -/
namespace MagicSquares.Witness.EdgeSieve

private theorem coefficient_den_unit {R S U : ℚ} (q : CoupledQuartics R S U)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 6545) : ¬ p ∣ R.den :=
  fun h => coupled_denominator_prime q hp h hd

theorem finite_pole_17_exclusions {R S U : ℚ} (q : CoupledQuartics R S U) :
    ¬ 17 ∣ S.num.natAbs ∧ ¬ 17 ∣ U.num.natAbs := by
  have hp : Nat.Prime 17 := by decide
  have h := quartic_numerator_residues q hp (coefficient_den_unit q hp (by decide))
  obtain ⟨_,hB,hC⟩ := quartic_numerator_prime_minima hp (by decide)
  exact ⟨fun b => absurd (hB (h.2.1 b)) (by decide),fun c => absurd (hC (h.2.2 c)) (by decide)⟩

private theorem kill_fourth {m p : ℕ} {a : ℤ} (h : p ∣ a.natAbs)
    (hz : (p : ZMod m)^4=0) : (a : ZMod m)^4=0 := by
  obtain ⟨k,hk⟩ := Int.natCast_dvd.mpr h
  rw [hk,Int.cast_mul,Int.cast_natCast,mul_pow,hz,zero_mul]

private def red5 : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) _
private def red7 : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 49) _

/-- At p=5 all three finite poles are excluded by the diagonal equations.
On the B and C disks the decisive congruence is modulo 25. -/
theorem finite_pole_5_exclusions {R S U : ℚ} (q : CoupledQuartics R S U) :
    ¬ 5 ∣ R.num.natAbs ∧ ¬ 5 ∣ S.num.natAbs ∧ ¬ 5 ∣ U.num.natAbs := by
  have hp : Nat.Prime 5 := by decide
  have hd := coefficient_den_unit q hp (by decide)
  let d : ZMod 25 := R.den
  let b : ZMod 25 := S.num
  let c : ZMod 25 := U.num
  have d0 : red5 d ≠ 0 := by
    rw [show red5 d = (R.den : ZMod 5) by simp [d,red5]]
    exact fun e => hd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  obtain ⟨e₁,e₂⟩ := coupled_integral_equations q
  have e : 77*U.num^4=17*S.num^4+960*(R.den:ℤ)^4 := by linarith only [e₁,e₂]
  have z : 77*c^4=17*b^4+960*d^4 := by
    simpa only [b,c,d,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      using congrArg (fun v : ℤ => (v : ZMod 25)) e
  have zd : (960 : ZMod 25)*d^4 ≠ 0 :=
    (show ∀ x : ZMod 25, red5 x ≠ 0 → (960:ZMod 25)*x^4 ≠ 0 by decide +kernel) d d0
  have b_to_c (hb : b^4=0) : c^4=0 := by
    have e := congrArg red5 (show 77*c^4=960*d^4 by simpa [hb] using z)
    have ec : 77*(red5 c)^4=0 := by
      simpa only [map_mul,map_pow,map_ofNat,show (960 : ZMod 5)=0 by decide,zero_mul] using e
    have c0 := (show ∀ x : ZMod 5, 77*x^4=0 → x=0 by decide +kernel) _ ec
    apply kill_fourth (p := 5) (m := 25) (a := U.num) _ (by decide)
    have c0' : (U.num : ZMod 5)=0 := by simpa [c,red5] using c0
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd U.num 5).mp c0')
  have c_to_b (hc : c^4=0) : b^4=0 := by
    have e := congrArg red5 (show 0=17*b^4+960*d^4 by simpa [hc] using z)
    have eb : 17*(red5 b)^4=0 := by
      simpa only [map_zero,map_mul,map_add,map_pow,map_ofNat,
        show (960 : ZMod 5)=0 by decide,zero_mul,add_zero] using e.symm
    have b0 := (show ∀ x : ZMod 5, 17*x^4=0 → x=0 by decide +kernel) _ eb
    apply kill_fourth (p := 5) (m := 25) (a := S.num) _ (by decide)
    have b0' : (S.num : ZMod 5)=0 := by simpa [b,red5] using b0
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd S.num 5).mp b0')
  have impossible (hb : b^4=0) (hc : c^4=0) : False := zd (by simpa [hb,hc] using z.symm)
  refine ⟨?_,?_,?_⟩
  · intro ha
    obtain ⟨r,_,er,_⟩ := (quartic_numerator_residues q hp hd).1 ha
    exact (show ¬ ∃ x : ZMod 5, 5*x^4=3 by decide +kernel) ⟨r,er⟩
  · intro hb
    have z := kill_fourth hb (by decide : (5:ZMod 25)^4=0)
    exact impossible z (b_to_c z)
  · intro hc
    have z := kill_fourth hc (by decide : (5:ZMod 25)^4=0)
    exact impossible (c_to_b z) z

/-- At p=7 the A and C disks fail modulo 49 and the B disk fails modulo 7. -/
theorem finite_pole_7_exclusions {R S U : ℚ} (q : CoupledQuartics R S U) :
    ¬ 7 ∣ R.num.natAbs ∧ ¬ 7 ∣ S.num.natAbs ∧ ¬ 7 ∣ U.num.natAbs := by
  have hp : Nat.Prime 7 := by decide
  have hd := coefficient_den_unit q hp (by decide)
  let d : ZMod 49 := R.den
  let a : ZMod 49 := R.num
  let c : ZMod 49 := U.num
  have d0 : red7 d ≠ 0 := by
    rw [show red7 d = (R.den : ZMod 7) by simp [d,red7]]
    exact fun e => hd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  obtain ⟨_,e₂⟩ := coupled_integral_equations q
  have z : 17*a^4+63*d^4=5*c^4 := by
    simpa only [a,c,d,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      using congrArg (fun v : ℤ => (v : ZMod 49)) e₂
  have zd : (63 : ZMod 49)*d^4 ≠ 0 :=
    (show ∀ x : ZMod 49, red7 x ≠ 0 → (63:ZMod 49)*x^4 ≠ 0 by decide +kernel) d d0
  have rem : 17*(red7 a)^4=5*(red7 c)^4 := by
    simpa only [map_mul,map_add,map_pow,map_ofNat,
      show (63 : ZMod 7)=0 by decide,zero_mul,add_zero] using congrArg red7 z
  have from_zero {u v : ℤ} (hr : 17*(red7 (u:ZMod 49))^4=5*(red7 (v:ZMod 49))^4)
      (hz : (u:ZMod 49)^4=0 ∨ (v:ZMod 49)^4=0) :
      (u:ZMod 49)^4=0 ∧ (v:ZMod 49)^4=0 := by
    have aux (n : ℤ) (hn : red7 (n:ZMod 49)=0) : (n:ZMod 49)^4=0 := by
      apply kill_fourth (p := 7) _ (by decide)
      exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp (by simpa [red7] using hn))
    have aux' (n : ℤ) (hn : (n:ZMod 49)^4=0) : (red7 (n:ZMod 49))^4=0 := by
      simpa only [map_pow,map_zero] using congrArg red7 hn
    rcases hz with h | h
    · refine ⟨h,aux _ ?_⟩
      rw [aux' _ h,mul_zero] at hr
      exact (show ∀ x : ZMod 7, 5*x^4=0 → x=0 by decide +kernel) _ hr.symm
    · refine ⟨aux _ ?_,h⟩
      rw [aux' _ h,mul_zero] at hr
      exact (show ∀ x : ZMod 7, 17*x^4=0 → x=0 by decide +kernel) _ hr
  have impossible (h : a^4=0 ∨ c^4=0) : False := by
    obtain ⟨ha,hc⟩ := from_zero rem h
    change a^4=0 at ha
    change c^4=0 at hc
    exact zd (by simpa [ha,hc] using z)
  refine ⟨fun h => impossible (Or.inl (kill_fourth h (by decide))),?_,
    fun h => impossible (Or.inr (kill_fourth h (by decide)))⟩
  intro hb
  obtain ⟨r,_,er,_⟩ := (quartic_numerator_residues q hp hd).2.1 hb
  exact (show ¬ ∃ x : ZMod 7, 77*x^4=(-3) by decide +kernel) ⟨r,er⟩

/-- The diagonal equations modulo 11 exclude all three finite poles. -/
theorem finite_pole_11_exclusions {R S U : ℚ} (q : CoupledQuartics R S U) :
    ¬ 11 ∣ R.num.natAbs ∧ ¬ 11 ∣ S.num.natAbs ∧ ¬ 11 ∣ U.num.natAbs := by
  have hp : Nat.Prime 11 := by decide
  have hd := coefficient_den_unit q hp (by decide)
  have h := quartic_numerator_residues q hp hd
  refine ⟨?_,?_,?_⟩
  · intro ha
    obtain ⟨_,r,_,er⟩ := h.1 ha
    exact (show ¬ ∃ x : ZMod 11, 5*x^4=63 by decide +kernel) ⟨r,er⟩
  · intro hb
    obtain ⟨r,_,er,_⟩ := h.2.1 hb
    exact (show ¬ ∃ x : ZMod 11, 77*x^4=(-3) by decide +kernel) ⟨r,er⟩
  · intro hc
    obtain ⟨r,_,er,_⟩ := h.2.2 hc
    exact (show ¬ ∃ x : ZMod 11, 17*x^4=(-63) by decide +kernel) ⟨r,er⟩

#print axioms finite_pole_5_exclusions
#print axioms finite_pole_7_exclusions
#print axioms finite_pole_11_exclusions
#print axioms finite_pole_17_exclusions

end MagicSquares.Witness.EdgeSieve
