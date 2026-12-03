import MagicSquareResearch.EdgeDenominatorTestsPadic

/-! Local lifting on the denominator branch and finite controls. -/
namespace MagicSquares.Witness.EdgeSieve

def poleFactor {A : Type*} [CommRing A] (z : A) (i : Fin 4) : A :=
  ![5049*z^4-1309,1309+2499*z^4,1309+99*z^4,1309-49*z^4] i

def poleQuartic {A : Type*} [CommRing A] (z : A) : A :=
  poleFactor z 0 * poleFactor z 1 * poleFactor z 2 * poleFactor z 3

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

/-- The listed residue classes suffice for all four leading cover equations. -/
theorem pole_factor_residue_roots (h13090 : (13090:ZMod p) ≠ 0)
    (sqNeg : IsSquare (-1:ZMod p)) (sq2 : IsSquare (2:ZMod p))
    (sq5 : IsSquare (5:ZMod p)) (sq7 : IsSquare (7:ZMod p))
    (sq11 : IsSquare (11:ZMod p)) (sq17 : IsSquare (17:ZMod p)) (i : Fin 4) :
    ∃ r : ZMod p, r ≠ 0 ∧ (upperCover i:ZMod p)*r^2=poleFactor 0 i := by
  have nUnit {n : ℕ} (h : n ∣ 13090) : (n:ZMod p) ≠ 0 := by
    intro e
    have d := ((ZMod.natCast_eq_zero_iff n p).mp e).trans h
    exact h13090 ((ZMod.natCast_eq_zero_iff 13090 p).mpr d)
  let a : ZMod p := upperCover i
  let f := poleFactor (0:ZMod p) i
  have uc : a ≠ 0 := nUnit (by fin_cases i <;> decide)
  have f0 : f ≠ 0 := by
    have hn := nUnit (by decide : (1309:ℕ) ∣ 13090)
    fin_cases i <;> simpa [f,poleFactor] using hn
  have sq : IsSquare (f*a) := by
    fin_cases i
    · rw [show f*a = (-1:ZMod p)*(5*7)*187^2 by norm_num [a,f,poleFactor,upperCover]]
      exact (sqNeg.mul (sq5.mul sq7)).mul (IsSquare.sq (187:ZMod p))
    · rw [show f*a = (2:ZMod p)*11*119^2 by norm_num [a,f,poleFactor,upperCover]]
      exact (sq2.mul sq11).mul (IsSquare.sq (119:ZMod p))
    · rw [show f*a = (2:ZMod p)*(7*17)*11^2 by norm_num [a,f,poleFactor,upperCover]]
      exact (sq2.mul (sq7.mul sq17)).mul (IsSquare.sq (11:ZMod p))
    · rw [show f*a = (5:ZMod p)*(11*17)*7^2 by norm_num [a,f,poleFactor,upperCover]]
      exact (sq5.mul (sq11.mul sq17)).mul (IsSquare.sq (7:ZMod p))
  obtain ⟨r, hr⟩ := sq.exists_sq
  have r0 : r ≠ 0 := fun h => (mul_ne_zero f0 uc) (by simp [hr,h])
  refine ⟨r/a, div_ne_zero r0 uc, ?_⟩
  change a*(r/a)^2=f
  rw [div_pow,← mul_div_assoc,← hr]
  field_simp [uc]

/-- Each admissible choice of fourth roots at infinity lifts over the
entire p-adic parameter disk, with all four cover factors and all three
tests. The factor-root hypotheses are just the upper cover at z=0. -/
theorem lift_edge_pole {z s : ℤ_[p]} (hz : red z=0) (hs : s=1 ∨ s= -1)
    (h2 : (2:ZMod p) ≠ 0) (h6545 : (6545:ZMod p) ≠ 0)
    (sq2 : IsSquare (2:ZMod p)) (sqNeg : IsSquare (-1:ZMod p))
    (sq6545 : IsSquare (6545:ZMod p)) {b c : ZMod p}
    (hb : b ≠ 0) (hc : c ≠ 0) (eb : 5*b^4=77) (ec : 5*c^4=17)
    (roots : ∀ i : Fin 4, ∃ r : ZMod p, r ≠ 0 ∧ (upperCover i:ZMod p)*r^2=poleFactor 0 i) :
    ∃ B C Y V : ℤ_[p], red B=b ∧ red C=c ∧ 5*B^4=77+3*z^4 ∧ 5*C^4=17+63*z^4 ∧
      Y=s*6545*(B*C)^2 ∧ red Y ≠ 0 ∧
      Y^2=1309*(1309+51*z^4)*(1309+4851*z^4) ∧
      poleQuartic z=(2*Y*V)^2 ∧
      (∀ i : Fin 4, ∃ r : ℤ_[p], poleFactor z i=(upperCover i:ℤ_[p])*r^2) ∧
      ∀ (i : Fin 3) (σ : ℤ_[p]), (σ=1 ∨ σ= -1) → IsSquare (scaledEdgeTest z Y σ i) := by
  have largeUnit : (13090:ZMod p) ≠ 0 := by
    rw [show (13090:ZMod p)=2*6545 by norm_num]
    exact mul_ne_zero h2 h6545
  have nUnit {n : ℕ} (h : n ∣ 13090) : (n:ZMod p) ≠ 0 := by
    intro e
    have d := ((ZMod.natCast_eq_zero_iff n p).mp e).trans h
    exact largeUnit ((ZMod.natCast_eq_zero_iff 13090 p).mpr d)
  have h4 : (4:ZMod p) ≠ 0 := by
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact pow_ne_zero _ h2
  have h1309 := nUnit (by decide : (1309:ℕ) ∣ 13090)
  have h5 : red (5:ℤ_[p]) ≠ 0 := by simpa [map_ofNat] using nUnit (by decide : (5:ℕ) ∣ 13090)
  obtain ⟨B,hB,_⟩ := edge_unit_power_lift (n := 4) h4 h5 hb
    (u := (77+3*z^4:ℤ_[p])) (by simpa [hz,map_ofNat] using eb)
  obtain ⟨C,hC,_⟩ := edge_unit_power_lift (n := 4) h4 h5 hc
    (u := (17+63*z^4:ℤ_[p])) (by simpa [hz,map_ofNat] using ec)
  let Y : ℤ_[p] := s*6545*(B*C)^2
  have sz : IsSquare (red s) ∧ red s ≠ 0 := by
    rcases hs with e | e
    · simp [e]
    · simpa [e] using sqNeg
  have Yr : red Y=red s*6545*(b*c)^2 := by simp [Y,hB.1,hC.1,map_ofNat]
  have Yu : red Y ≠ 0 := by
    rw [Yr]
    exact mul_ne_zero (mul_ne_zero sz.2 h6545) (pow_ne_zero _ (mul_ne_zero hb hc))
  have sY : IsSquare (red Y) := by rw [Yr]; exact (sz.1.mul sq6545).mul (IsSquare.sq _)
  have e₁ : 1309+51*z^4=85*B^4 := by linear_combination -17*hB.2
  have e₂ : 1309+4851*z^4=385*C^4 := by linear_combination -77*hC.2
  have ss : s^2=1 := by rcases hs with r | r <;> simp [r]
  have eY : Y^2=1309*(1309+51*z^4)*(1309+4851*z^4) := by
    rw [e₁,e₂]
    dsimp [Y]
    rw [mul_pow,mul_pow,ss]
    ring
  let W := poleQuartic z
  have Wr : red W= -(1309:ZMod p)^4 := by
    simp [W,poleQuartic,poleFactor,hz,map_ofNat]; ring
  have W0 : red W ≠ 0 := by rw [Wr]; exact neg_ne_zero.mpr (pow_ne_zero _ h1309)
  have ws : IsSquare (red W) := by
    obtain ⟨r,hr⟩ := sqNeg.exists_sq
    refine (isSquare_iff_exists_sq _).mpr ⟨r*(1309:ZMod p)^2,?_⟩
    rw [Wr]
    linear_combination (1309:ZMod p)^4*hr
  let a := (2*Y)^2
  have a0 : red a ≠ 0 := by
    simp only [a,map_pow,map_mul,map_ofNat]
    exact pow_ne_zero _ (mul_ne_zero h2 Yu)
  obtain ⟨r,hr⟩ := (ws.div (show IsSquare (red a) by simpa [a,map_ofNat] using IsSquare.sq (2*red Y))).exists_sq
  have r0 : r ≠ 0 := fun e => (div_ne_zero W0 a0) (by simp [hr,e])
  have rh : red a*r^2=red W := by
    rw [←hr,←mul_div_assoc,mul_div_cancel_left₀ _ a0]
  obtain ⟨V,hV,_⟩ := edge_unit_power_lift (n := 2) h2 a0 r0 rh
  refine ⟨B,C,Y,V,hB.1,hC.1,hB.2,hC.2,rfl,Yu,eY,?_,?_,?_⟩
  · have eq := hV.2.symm
    dsimp [W,a] at eq
    rw [eq,mul_pow (2*Y) V]
  · intro i
    obtain ⟨r,hr,er⟩ := roots i
    have divi : upperCover i ∣ 13090 := by fin_cases i <;> decide
    have uc : red (upperCover i:ℤ_[p]) ≠ 0 := by simpa using nUnit divi
    have redi : red (poleFactor z i)=poleFactor (0:ZMod p) i := by
      fin_cases i <;> simp [poleFactor,hz,map_ofNat]
    obtain ⟨x,hx,_⟩ := edge_unit_power_lift (n := 2) h2 uc hr
      (u := poleFactor z i) (by simpa [redi] using er)
    exact ⟨x,hx.2.symm⟩
  · intro i σ es
    exact (scaled_edge_test_square_iff hz Yu es h2 h1309 sq2 sqNeg i).mpr sY

end Padic

/-- All the earlier leading conditions hold at 97, but the first recovered
test's leading square class fails there. This is a finite residue control. -/
theorem old_pole_conditions97 :
    Nat.Prime 97 ∧ 97%8=1 ∧
    (77:ZMod 97)=5*21^4 ∧ (17:ZMod 97)=5*3^4 ∧
    (∀ i : Fin 4, ∃ r : ZMod 97, r ≠ 0 ∧ (upperCover i:ZMod 97)*r^2=poleFactor 0 i) ∧
    ¬ IsSquare (6545:ZMod 97) := by
  unfold IsSquare
  decide +kernel

/-- A nonzero pole-chart parameter, with all equations and square roots
checked modulo 1409 to the fifth power. -/
theorem pole_control_mod_1409_pow_five :
    let z : ZMod (1409^5) := 1409
    let B : ZMod (1409^5) := 947803798506293
    let C : ZMod (1409^5) := 1812075455363477
    let Y : ZMod (1409^5) := 3938232020440635
    let V : ZMod (1409^5) := 2595648328136173
    z ≠ 0 ∧ 5*B^4=77+3*z^4 ∧ 5*C^4=17+63*z^4 ∧ Y=6545*(B*C)^2 ∧
    Y^2=1309*(1309+51*z^4)*(1309+4851*z^4) ∧ poleQuartic z=(2*Y*V)^2 ∧
    poleFactor z 0=935*1833166384619674^2 ∧
    poleFactor z 1=238*4186193007564922^2 ∧
    poleFactor z 2=22*4065219335729810^2 ∧
    poleFactor z 3=35*5082675387038994^2 ∧
    scaledEdgeTest z Y 1 0=4237547904941479^2 ∧
    scaledEdgeTest z Y 1 1=2237030568381071^2 ∧
    scaledEdgeTest z Y 1 2=269019216110954^2 := by decide +kernel

/-- The accepted first-test class and both accepted trailing normalized
tests can be non-fourth powers, even on an admissible pole disk. -/
theorem no_fourth_power_at_1409 :
    let Y : ZMod 1409 := 3938232020440635
    (¬ ∃ r : ZMod 1409, (6545:ZMod 1409)=r^4) ∧
    (¬ ∃ r : ZMod 1409, scaledEdgeTest 0 Y 1 1=r^4) ∧
    (¬ ∃ r : ZMod 1409, scaledEdgeTest 0 Y 1 2=r^4) := by
  let _ : Fact (Nat.Prime 1409) := ⟨denominator_residue_control.1⟩
  have no_fourth {x : ZMod 1409} (hx : x^352 = -1) : ¬ ∃ r : ZMod 1409, x=r^4 := by
    rintro ⟨r,hr⟩
    have r0 : r ≠ 0 := by
      intro h
      rw [hr,h] at hx
      norm_num at hx
    have q : x^352 = 1 := by
      rw [hr,←pow_mul]
      exact ZMod.pow_card_sub_one_eq_one r0
    exact (by decide : (1:ZMod 1409) ≠ -1) (q.symm.trans hx)
  exact ⟨no_fourth (by decide +kernel), no_fourth (by decide +kernel), no_fourth (by decide +kernel)⟩

#print axioms pole_factor_residue_roots
#print axioms lift_edge_pole
#print axioms old_pole_conditions97
#print axioms pole_control_mod_1409_pow_five
#print axioms no_fourth_power_at_1409

end MagicSquares.Witness.EdgeSieve
