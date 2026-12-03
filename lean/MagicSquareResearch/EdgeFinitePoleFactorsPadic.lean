import MagicSquareResearch.EdgeFinitePoleFactors

/-! Hensel lifting for the affine upper cover at the three finite poles. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

def finitePoleAbscissa {K : Type*} [CommRing K] (j : Fin 3) (x : K) : K :=
  (![1309*x^4,85*x^4-51,385*x^4-4851] j)

def finitePoleQuarticCoeff (j : Fin 3) : ℕ := ![5,77,17] j

def finitePoleLeftValue {K : Type*} [CommRing K] (j : Fin 3) (x : K) : K :=
  ![77*x^4+3,5*x^4-3,5*x^4-63] j

def finitePoleRightValue {K : Type*} [CommRing K] (j : Fin 3) (x : K) : K :=
  ![17*x^4+63,17*x^4+960,77*x^4-960] j

def finitePoleR {K : Type*} (j : Fin 3) (x b _c : K) : K := ![x,b,b] j
def finitePoleS {K : Type*} (j : Fin 3) (x b c : K) : K := ![b,x,c] j
def finitePoleU {K : Type*} (j : Fin 3) (x _b c : K) : K := ![c,c,x] j

/-- The diagonal system in each pivot chart is equivalent to two independent
monomial equations, with the three cubic factors forced by the chart. -/
theorem finite_pole_quartic_identity {K : Type*} [Field K]
    (j : Fin 3) {x b c : K}
    (hb : (finitePoleQuarticCoeff j : K)*b^4=finitePoleLeftValue j x)
    (hc : (finitePoleQuarticCoeff j : K)*c^4=finitePoleRightValue j x) :
    let t := finitePoleAbscissa j x
    t=1309*(finitePoleR j x b c)^4 ∧
    t+51=85*(finitePoleS j x b c)^4 ∧
    t+4851=385*(finitePoleU j x b c)^4 := by
  fin_cases j <;> simp [finitePoleAbscissa,finitePoleR,finitePoleS,finitePoleU,
    finitePoleQuarticCoeff,finitePoleLeftValue,finitePoleRightValue] at hb hc ⊢
  · exact ⟨by linear_combination -17*hb, by linear_combination -77*hc⟩
  · exact ⟨by linear_combination -17*hb, by linear_combination -5*hc⟩
  · exact ⟨by linear_combination -77*hb, by linear_combination -5*hc⟩

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

/-- Every parameter in the disk lifts each pair of nonzero fourth roots
of its two constant terms. -/
theorem finite_pole_quartics_lift (j : Fin 3) (h4 : (4:ZMod p) ≠ 0)
    {x : ℤ_[p]} (hx : red x=0)
    (hcoeff : (finitePoleQuarticCoeff j : ZMod p) ≠ 0)
    {b c : ZMod p} (hb : b ≠ 0) (hc : c ≠ 0)
    (eb : (finitePoleQuarticCoeff j : ZMod p)*b^4=finitePoleLeftValue j 0)
    (ec : (finitePoleQuarticCoeff j : ZMod p)*c^4=finitePoleRightValue j 0) :
    ∃ B C : ℤ_[p], red B=b ∧ red C=c ∧
      (finitePoleQuarticCoeff j : ℤ_[p])*B^4=finitePoleLeftValue j x ∧
      (finitePoleQuarticCoeff j : ℤ_[p])*C^4=finitePoleRightValue j x := by
  have lf : red (finitePoleLeftValue j x) = finitePoleLeftValue j 0 := by
    fin_cases j <;> simp [finitePoleLeftValue,hx,map_ofNat]
  have rt : red (finitePoleRightValue j x) = finitePoleRightValue j 0 := by
    fin_cases j <;> simp [finitePoleRightValue,hx,map_ofNat]
  obtain ⟨B,hB,_⟩ := edge_unit_power_lift (n := 4) h4
    (by simpa using hcoeff : red (finitePoleQuarticCoeff j : ℤ_[p]) ≠ 0) hb
    (u := finitePoleLeftValue j x) (by simpa [lf] using eb)
  obtain ⟨C,hC,_⟩ := edge_unit_power_lift (n := 4) h4
    (by simpa using hcoeff : red (finitePoleQuarticCoeff j : ℤ_[p]) ≠ 0) hc
    (u := finitePoleRightValue j x) (by simpa [rt] using ec)
  exact ⟨B,C,hB.1,hC.1,hB.2,hC.2⟩

private theorem finite_pole_unit {n : ℕ} (h : (39270 : ZMod p) ≠ 0)
    (hn : n ∣ 39270) : (n : ZMod p) ≠ 0 :=
  fun e => h ((ZMod.natCast_eq_zero_iff 39270 p).mpr
    (((ZMod.natCast_eq_zero_iff n p).mp e).trans hn))

/-- The four table entries suffice to lift every upper-cover factor on the disk. -/
theorem finite_pole_factors_lift (hgood : (39270:ZMod p) ≠ 0)
    {t : ℤ_[p]} {j : Fin 3} (ht : red t=finitePole j)
    (sq : ∀ i : Fin 4, IsSquare (finitePoleClass (K := ZMod p) j i)) :
    ∀ i : Fin 4, ∃ u : ℤ_[p], red u ≠ 0 ∧ factors t 1 i=(upperCover i:ℤ_[p])*u^2 := by
  intro i
  have h2 := finite_pole_unit hgood (by decide : (2:ℕ) ∣ 39270)
  let a := (upperCover i : ZMod p)
  let f := factors (finitePole j : ZMod p) 1 i
  have hfa : IsSquare (a*f) := (finite_pole_factor_class_iff hgood j i).mpr (sq i)
  have au : a ≠ 0 := finite_pole_unit hgood (by fin_cases i <;> decide)
  have fu : f ≠ 0 := by
    have help {n : ℕ} (hn : n ∣ 39270^4) : (n : ZMod p) ≠ 0 := by
      intro e
      have hz := (ZMod.natCast_eq_zero_iff (39270^4) p).mpr
        (((ZMod.natCast_eq_zero_iff n p).mp e).trans hn)
      exact pow_ne_zero 4 hgood (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)
    fin_cases j <;> fin_cases i <;> norm_num [f,finitePole,factors]
    · exact help (n := 5049) (by decide)
    · exact help (n := 2499) (by decide)
    · exact help (n := 99) (by decide)
    · exact help (n := 49) (by decide)
    · exact help (n := 5100) (by decide)
    · exact help (n := 2448) (by decide)
    · exact help (n := 48) (by decide)
    · exact help (n := 100) (by decide)
    · exact help (n := 9900) (by decide)
    · exact help (n := 2352) (by decide)
    · exact help (n := 4752) (by decide)
    · exact help (n := 4900) (by decide)
  obtain ⟨r,er⟩ := hfa.exists_sq
  have ru : r ≠ 0 := fun e => (mul_ne_zero au fu) (by simp [er,e])
  have scale : a*(r/a)^2=f := by
    rw [div_pow,← er]
    field_simp [au]
  have redf : red (factors t 1 i) = f := by
    fin_cases i <;> simp [factors,ht,f,map_ofNat]
  obtain ⟨u,eu,_⟩ := edge_unit_power_lift (n := 2) h2
    (by simpa [a] using au : red (upperCover i : ℤ_[p]) ≠ 0)
    (div_ne_zero ru au) (u := factors t 1 i) (by simpa [redf,a] using scale)
  exact ⟨u,by rw [eu.1]; exact div_ne_zero ru au,eu.2.symm⟩

/-- Every good residue datum lifts throughout its parameter disk. -/
theorem lift_edge_finite_pole (j : Fin 3) (hgood : (39270:ZMod p) ≠ 0)
    {x : ℤ_[p]} (hx : red x=0) {b c : ZMod p} (hb : b ≠ 0) (hc : c ≠ 0)
    (eb : (finitePoleQuarticCoeff j : ZMod p)*b^4=finitePoleLeftValue j 0)
    (ec : (finitePoleQuarticCoeff j : ZMod p)*c^4=finitePoleRightValue j 0)
    (sq : ∀ i : Fin 4, IsSquare (finitePoleClass (K := ZMod p) j i)) :
    ∃ B C : ℤ_[p], red B=b ∧ red C=c ∧
      (finitePoleQuarticCoeff j : ℤ_[p])*B^4=finitePoleLeftValue j x ∧
      (finitePoleQuarticCoeff j : ℤ_[p])*C^4=finitePoleRightValue j x ∧
      ∀ i : Fin 4, ∃ u : ℤ_[p], red u ≠ 0 ∧
        factors (finitePoleAbscissa j x) 1 i=(upperCover i:ℤ_[p])*u^2 := by
  have h2 := finite_pole_unit hgood (by decide : (2:ℕ) ∣ 39270)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact pow_ne_zero _ h2
  have hcoeff : (finitePoleQuarticCoeff j : ZMod p) ≠ 0 :=
    finite_pole_unit hgood (by fin_cases j <;> decide)
  obtain ⟨B,C,hB,hC,eB,eC⟩ := finite_pole_quartics_lift j h4 hx hcoeff hb hc eb ec
  have ht : red (finitePoleAbscissa j x) = finitePole j := by
    fin_cases j <;> simp [finitePoleAbscissa,finitePole,hx,map_ofNat]
  exact ⟨B,C,hB,hC,eB,eC,finite_pole_factors_lift hgood ht sq⟩

end Padic

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- At p=17 the A disk survives all four cover factors and both quartics.
The first two factor equations are lifted after cancelling 17. -/
theorem lift_edge_finite_pole_A_at17 {x : ℤ_[17]} (hx : PadicInt.toZMod x=0) :
    ∃ B C : ℤ_[17], 5*B^4=77*x^4+3 ∧ 5*C^4=17*x^4+63 ∧
      (∀ i : Fin 4, ∃ u : ℤ_[17], PadicInt.toZMod u ≠ 0 ∧
        factors (1309*x^4) 1 i=(upperCover i:ℤ_[17])*u^2) := by
  obtain ⟨B,C,_,_,eB,eC⟩ := finite_pole_quartics_lift (p := 17) 0 (x := x)
    (by decide) hx (by decide) (b := 6) (c := 2) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  refine ⟨B,C,?_,?_,?_⟩
  · simpa [finitePoleQuarticCoeff,finitePoleLeftValue] using eB
  · simpa [finitePoleQuarticCoeff,finitePoleRightValue] using eC
  intro i
  let a : ℤ_[17] := ![55,14,22,35] i
  let f : ℤ_[17] := ![297-77*x^4,147+77*x^4,99+1309*x^4,1309*x^4-49] i
  let r : ZMod 17 := ![6,6,8,6] i
  have a0 : PadicInt.toZMod a ≠ 0 := by
    fin_cases i <;> simp [a,map_ofNat] <;> decide
  have r0 : r ≠ 0 := by fin_cases i <;> decide
  have er : PadicInt.toZMod a*r^2=PadicInt.toZMod f := by
    fin_cases i <;> simp [a,f,r,hx,map_ofNat] <;> decide +kernel
  obtain ⟨u,hu,_⟩ := edge_unit_power_lift (n := 2) (by decide) a0 r0 er
  refine ⟨u,by rw [hu.1]; exact r0,?_⟩
  have eq := hu.2
  fin_cases i <;> simp [a,f] at eq <;> simp [factors,upperCover]
  · linear_combination -17*eq
  · linear_combination -17*eq
  · linear_combination -eq
  · linear_combination -eq

#print axioms lift_edge_finite_pole
#print axioms lift_edge_finite_pole_A_at17
#print axioms finite_pole_quartic_identity
#print axioms finite_pole_quartics_lift
#print axioms finite_pole_factors_lift

end MagicSquares.Witness.EdgeSieve
