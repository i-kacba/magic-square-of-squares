import MagicSquareResearch.EdgeDenominatorTestsBranch
import MagicSquareResearch.EdgePolePrimeMinimum

/-! Full local solvability of the normalized infinity disk. -/
namespace MagicSquares.Witness.EdgeSieve

/-- A prime above all the coefficient primes avoids their product. -/
theorem full_physical_coefficients {p : ℕ} (hp : p.Prime) (large : 77<p) : ¬p ∣ 6545 := by
  intro d
  change p∣5*(77*17) at d
  rcases hp.dvd_mul.mp d with h | h
  · have := Nat.le_of_dvd (by decide : 0<5) h
    omega
  · rcases hp.dvd_mul.mp h with h | h
    · exact (Nat.not_le_of_lt large) (Nat.le_of_dvd (by decide) h)
    · have := Nat.le_of_dvd (by decide : 0<17) h
      omega

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

private theorem cancel_sq {a b : ZMod p} (ha : a≠0) (sa : IsSquare a)
    (h : IsSquare (a*b)) : IsSquare b := by
  have H := h.div sa
  rwa [mul_div_cancel_left₀ _ ha] at H

/-- All four upper factors, both quartics, both curve equations, and both
signs of each of the three actual recovered tests in the infinity chart. -/
def FullInfinityLocal (z : ℤ_[p]) : Prop :=
  ∃ B C Y V : ℤ_[p], red B≠0 ∧ red C≠0 ∧ red Y≠0 ∧
    5*B^4=77+3*z^4 ∧ 5*C^4=17+63*z^4 ∧ Y=6545*(B*C)^2 ∧
    Y^2=1309*(1309+51*z^4)*(1309+4851*z^4) ∧ poleQuartic z=(2*Y*V)^2 ∧
    (∀ i : Fin 4, ∃ r : ℤ_[p], poleFactor z i=(upperCover i:ℤ_[p])*r^2) ∧
    ∀ (i : Fin 3) (σ : ℤ_[p]), (σ=1 ∨ σ= -1) →
      IsSquare (signedEdgeTest (1309/(z:ℚ_[p])^4) ((Y:ℚ_[p])/(z:ℚ_[p])^6) (σ:ℚ_[p]) i)

theorem full_infinity_local_iff {z : ℤ_[p]} (hz : red z=0) (hz0 : z≠0) :
    FullInfinityLocal z ↔ PolePrime p := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨B,C,Y,V,b0,c0,y0,eB,eC,eY,_,_,F,T⟩
    have e77 : (5:ZMod p)*(red B)^4=77 := by
      simpa [hz,map_ofNat] using congrArg red eB
    have e17 : (5:ZMod p)*(red C)^4=17 := by
      simpa [hz,map_ofNat] using congrArg red eC
    have h5 : (5:ZMod p)≠0 := by
      intro h
      have e : (1:ZMod p)=2*77-9*17 := by norm_num
      rw [←e77,←e17,h] at e
      norm_num at e
    have h77 : (77:ZMod p)≠0 := e77 ▸ mul_ne_zero h5 (pow_ne_zero _ b0)
    have h17 : (17:ZMod p)≠0 := e17 ▸ mul_ne_zero h5 (pow_ne_zero _ c0)
    have h1309 : (1309:ZMod p)≠0 := by
      rw [show (1309:ZMod p)=77*17 by norm_num]
      exact mul_ne_zero h77 h17
    have h7 : (7:ZMod p)≠0 := fun h => h77 (by rw [show (77:ZMod p)=7*11 by norm_num,h,zero_mul])
    have h11 : (11:ZMod p)≠0 := fun h => h77 (by rw [show (77:ZMod p)=7*11 by norm_num,h,mul_zero])
    have reduc (i : Fin 4) : ∃ r : ZMod p, poleFactor (0:ZMod p) i=(upperCover i:ZMod p)*r^2 := by
      obtain ⟨r,e⟩ := F i
      have E : red (poleFactor z i)=poleFactor (0:ZMod p) i := by
        fin_cases i <;> simp [poleFactor,hz,map_ofNat]
      exact ⟨red r,by simpa only [E,map_mul,map_natCast,map_pow] using congrArg red e⟩
    have h2 : (2:ZMod p)≠0 := by
      intro h
      obtain ⟨r,er⟩ := reduc 2
      exact h1309 (by simpa [poleFactor,upperCover,show (22:ZMod p)=2*11 by norm_num,h] using er)
    have fSq (i : Fin 4) : IsSquare ((upperCover i:ZMod p)*poleFactor (0:ZMod p) i) := by
      obtain ⟨r,er⟩ := reduc i
      exact (isSquare_iff_exists_sq _).mpr ⟨(upperCover i:ZMod p)*r,by rw [er]; ring⟩
    have s517 : IsSquare ((5:ZMod p)*17) := by
      rw [←e17]
      exact (isSquare_iff_exists_sq _).mpr ⟨5*(red C)^2,by ring⟩
    have s577 : IsSquare ((5:ZMod p)*77) := by
      rw [←e77]
      exact (isSquare_iff_exists_sq _).mpr ⟨5*(red B)^2,by ring⟩
    have s11 : IsSquare (11:ZMod p) := by
      apply cancel_sq (mul_ne_zero (mul_ne_zero h5 h17) (pow_ne_zero _ h7))
        (s517.mul (IsSquare.sq (7:ZMod p)))
      have F3 := fSq 3
      rwa [show (upperCover 3:ZMod p)*poleFactor (0:ZMod p) 3=(5*17*7^2)*11 by
        change (35:ZMod p)*(1309-49*0^4)=(5*17*7^2)*11
        norm_num] at F3
    have s2 : IsSquare (2:ZMod p) := by
      have h119 : (119:ZMod p)≠0 := by
        rw [show (119:ZMod p)=7*17 by norm_num]
        exact mul_ne_zero h7 h17
      apply cancel_sq (mul_ne_zero h11 (pow_ne_zero _ h119)) (s11.mul (IsSquare.sq (119:ZMod p)))
      have F1 := fSq 1
      rwa [show (upperCover 1:ZMod p)*poleFactor (0:ZMod p) 1=(11*119^2)*2 by
        norm_num [upperCover,poleFactor]] at F1
    have s35 : IsSquare ((5:ZMod p)*7) :=
      cancel_sq h11 s11 (by rwa [← show (5:ZMod p)*77=11*(5*7) by norm_num])
    have hn : IsSquare (-1:ZMod p) := by
      have h187 : (187:ZMod p)≠0 := by
        rw [show (187:ZMod p)=11*17 by norm_num]
        exact mul_ne_zero h11 h17
      apply cancel_sq (mul_ne_zero (mul_ne_zero h5 h7) (pow_ne_zero _ h187))
        (s35.mul (IsSquare.sq (187:ZMod p)))
      have F0 := fSq 0
      rwa [show (upperCover 0:ZMod p)*poleFactor (0:ZMod p) 0=(5*7*187^2)*(-1) by
        norm_num [upperCover,poleFactor]] at F0
    have hp2 : p≠2 := fun e => h2 ((ZMod.natCast_eq_zero_iff 2 p).mpr (by simp [e]))
    have m8 := (ZMod.exists_sq_eq_two_iff hp2).mp s2
    have m4 := ZMod.exists_sq_eq_neg_one_iff.mp hn
    have h8 : p%8=1 := by omega
    have ysq := (signed_edge_test_square_iff hz0 hz y0 (Or.inl rfl) h2 h1309 s2 hn 0).mp
      (T 0 1 (Or.inl rfl))
    have ry : red Y=6545*(red B*red C)^2 := by simp [eY,map_ofNat]
    have s6545 : IsSquare (6545:ZMod p) := by
      apply cancel_sq (pow_ne_zero _ (mul_ne_zero b0 c0)) (IsSquare.sq (red B*red C))
      rw [ry] at ysq
      simpa only [mul_comm] using ysq
    have s1309 : IsSquare (1309:ZMod p) := by
      rw [show (1309:ZMod p)=77*17 by norm_num,←e77,←e17]
      exact (isSquare_iff_exists_sq _).mpr ⟨5*(red B*red C)^2,by ring⟩
    have s5 : IsSquare (5:ZMod p) :=
      cancel_sq h1309 s1309 (by rwa [← show (6545:ZMod p)=1309*5 by norm_num])
    have s7 : IsSquare (7:ZMod p) := cancel_sq h5 s5 s35
    have s17 : IsSquare (17:ZMod p) := by
      rw [←e17]
      exact s5.mul ((isSquare_iff_exists_sq _).mpr ⟨(red C)^2,by ring⟩)
    exact ⟨h8,s5,s7,s17,red B,red C,b0,c0,e77.symm,e17.symm⟩
  · intro H
    have large := pole_prime_minimum hp H
    obtain ⟨h8,s5,s7,s17,b,c,b0,c0,e77,e17⟩ := H
    have hcoef := full_physical_coefficients hp (by omega)
    have h6545 : (6545:ZMod p)≠0 := fun h => hcoef ((ZMod.natCast_eq_zero_iff 6545 p).mp h)
    have h2 : (2:ZMod p)≠0 := fun h => by
      have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      omega
    have h1309 : (1309:ZMod p)≠0 := by
      intro h
      exact hcoef (((ZMod.natCast_eq_zero_iff 1309 p).mp h).trans (by decide))
    have h13090 : (13090:ZMod p)≠0 := by
      rw [show (13090:ZMod p)=2*6545 by norm_num]
      exact mul_ne_zero h2 h6545
    have hn : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have s2 : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
    have h35 : ((5:ZMod p)*7)≠0 := by
      intro h
      have t : (6545:ZMod p)=(5*7)*(11*17) := by norm_num
      rw [h,zero_mul] at t
      exact h6545 t
    have s77 : IsSquare (77:ZMod p) := by
      rw [e77]
      exact s5.mul ((isSquare_iff_exists_sq _).mpr ⟨b^2,by ring⟩)
    have s11 : IsSquare (11:ZMod p) := cancel_sq h35 (s5.mul s7)
      (by rw [show (5:ZMod p)*7*11=5*77 by norm_num]; exact s5.mul s77)
    have s6545 : IsSquare (6545:ZMod p) := by
      rw [show (6545:ZMod p)=5*7*11*17 by norm_num]
      exact ((s5.mul s7).mul s11).mul s17
    obtain ⟨B,C,Y,V,hB,hC,eB,eC,eY,uY,cy,qy,F,T⟩ := lift_edge_pole (s := (1:ℤ_[p]))
      hz (Or.inl rfl) h2 h6545 s2 hn s6545 b0 c0 e77.symm e17.symm
      (pole_factor_residue_roots h13090 hn s2 s5 s7 s11 s17)
    refine ⟨B,C,Y,V,by rwa [hB],by rwa [hC],uY,eB,eC,by simpa using eY,cy,qy,F,?_⟩
    intro i σ hs
    exact (signed_edge_test_square_iff hz0 hz uY hs h2 h1309 s2 hn i).mpr
      ((scaled_edge_test_square_iff hz uY hs h2 h1309 s2 hn i).mp (T i σ hs))

end Padic

private theorem uniformizer_properties (p : ℕ) [Fact p.Prime] :
    PadicInt.toZMod (p:ℤ_[p])=0 ∧ (p:ℤ_[p])≠0 := by
  have hp : p.Prime := Fact.out
  exact ⟨by simp,by exact_mod_cast hp.ne_zero⟩

theorem full_infinity_at_1409 :
    ∃ hp : Nat.Prime 1409, let _ : Fact (Nat.Prime 1409) := ⟨hp⟩
                          FullInfinityLocal (1409:ℤ_[1409]) := by
  obtain ⟨hp,H⟩ := minimum_residue_control
  let _ : Fact (Nat.Prime 1409) := ⟨hp⟩
  obtain ⟨hz,hz0⟩ := uniformizer_properties 1409
  exact ⟨hp,(full_infinity_local_iff hz hz0).mpr H⟩

/-- The denominator threshold is attained by the full local system. -/
theorem full_infinity_isLeast :
    IsLeast {p : ℕ | ∃ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
                                     FullInfinityLocal (p:ℤ_[p])} 1409 := by
  refine ⟨full_infinity_at_1409,?_⟩
  rintro p ⟨hp,H⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hz,hz0⟩ := uniformizer_properties p
  exact pole_prime_minimum hp ((full_infinity_local_iff hz hz0).mp H)

theorem full_infinity_minimum_of_pole_prime {p : ℕ} (hp : p.Prime) (H : PolePrime p) :
    1409≤p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hz,hz0⟩ := uniformizer_properties p
  exact full_infinity_isLeast.2 (show ∃ h : p.Prime, let _ : Fact p.Prime := ⟨h⟩
    FullInfinityLocal (p:ℤ_[p]) from ⟨hp,(full_infinity_local_iff hz hz0).mpr H⟩)

#print axioms full_infinity_local_iff
#print axioms full_infinity_at_1409
#print axioms full_infinity_isLeast
#print axioms full_infinity_minimum_of_pole_prime
end MagicSquares.Witness.EdgeSieve
