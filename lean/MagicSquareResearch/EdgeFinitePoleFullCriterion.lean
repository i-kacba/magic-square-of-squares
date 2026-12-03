import MagicSquareResearch.EdgeFinitePoleFullSigned
import MagicSquareResearch.EdgeFiniteGridCriterion
import MagicSquareResearch.EdgeFiniteSquareClasses

/-! Exact local solvability of the full signed system, and necessity at reduced lifts. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

structure FinitePoleAdmissible (p : ℕ) (j : Fin 3) : Prop where
  quartics : ∃ b c : ZMod p, b ≠ 0 ∧ c ≠ 0 ∧
    (finitePoleQuarticCoeff j : ZMod p)*b^4=finitePoleLeftValue j 0 ∧
    (finitePoleQuarticCoeff j : ZMod p)*c^4=finitePoleRightValue j 0
  factors : ∀ i : Fin 4, IsSquare (finitePoleClass (K := ZMod p) j i)
  physical : IsSquare (finitePhysicalClass (K := ZMod p) j)

section Padic
variable {p : ℕ} [Fact p.Prime]
local notation "red" => PadicInt.toZMod (p := p)

/-- The pivot coordinate is x and the other two coordinates are in their
original order. The ordinate used in the tests is the positive algebraic
choice x²·6545·(bc)². Testing both signs gives the other ordinate as well. -/
def FinitePoleLocal (j : Fin 3) (x : ℤ_[p]) : Prop :=
  ∃ b c : ℤ_[p], red b ≠ 0 ∧ red c ≠ 0 ∧
    (finitePoleQuarticCoeff j : ℤ_[p])*b^4=finitePoleLeftValue j x ∧
    (finitePoleQuarticCoeff j : ℤ_[p])*c^4=finitePoleRightValue j x ∧
    (∀ i : Fin 4, ∃ u : ℤ_[p],
      factors (finitePoleAbscissa j x) 1 i=(upperCover i:ℤ_[p])*u^2) ∧
    ∀ (i : Fin 3) (s : ℤ_[p]), (s=1 ∨ s= -1) →
      IsSquare (signedEdgeTest (finitePoleAbscissa j (x:ℚ_[p]))
        ((x:ℚ_[p])^2*(6545*((b:ℚ_[p])*(c:ℚ_[p]))^2)) (s:ℚ_[p]) i)

/-- The seven residue requirements characterize the full signed system at
every nonzero parameter in a good finite disk. -/
theorem finite_pole_local_iff (j : Fin 3) (good : (39270:ZMod p) ≠ 0)
    (h8 : p%8=1) {x : ℤ_[p]} (hx : red x=0) (hx0 : x ≠ 0) :
    FinitePoleLocal j x ↔ FinitePoleAdmissible p j := by
  constructor
  · rintro ⟨b,c,hb,hc,eB,eC,F,S⟩
    have eL : red (finitePoleLeftValue j x)=finitePoleLeftValue j 0 := by
      fin_cases j <;> simp [finitePoleLeftValue,hx,map_ofNat]
    have eR : red (finitePoleRightValue j x)=finitePoleRightValue j 0 := by
      fin_cases j <;> simp [finitePoleRightValue,hx,map_ofNat]
    have hT : red (finitePoleAbscissa j x)=finitePole j := by
      fin_cases j <;> simp [finitePoleAbscissa,finitePole,hx,map_ofNat]
    refine ⟨⟨red b,red c,hb,hc,?_,?_⟩,?_,?_⟩
    · simpa only [map_mul,map_pow,map_natCast,eL] using congrArg red eB
    · simpa only [map_mul,map_pow,map_natCast,eR] using congrArg red eC
    · intro i
      obtain ⟨u,eu⟩ := F i
      have hf : red (factors (finitePoleAbscissa j x) 1 i) = factors (finitePole j) 1 i := by
        fin_cases i <;> simp [factors,hT,map_ofNat]
      have eq : factors (finitePole j) 1 i=(upperCover i:ZMod p)*(red u)^2 := by
        simpa only [hf,map_mul,map_pow,map_natCast] using congrArg red eu
      apply (finite_pole_factor_class_iff good j i).mp
      refine (isSquare_iff_exists_sq _).mpr ⟨(upperCover i:ZMod p)*red u,?_⟩
      rw [eq]
      ring
    · exact (signed_edge_finite_pole_iff j 0 good h8 hx hx0 hb hc (Or.inl rfl)).mp
        (S 0 1 (Or.inl rfl))
  · rintro ⟨⟨b,c,hb,hc,eb,ec⟩,F,S⟩
    obtain ⟨B,C,hB,hC,eB,eC,F'⟩ := lift_edge_finite_pole j good hx hb hc eb ec F
    have b0 : red B ≠ 0 := hB ▸ hb
    have c0 : red C ≠ 0 := hC ▸ hc
    refine ⟨B,C,b0,c0,eB,eC,?_,?_⟩
    · intro i
      obtain ⟨u,_,e⟩ := F' i
      exact ⟨u,e⟩
    · intro i s hs
      exact (signed_edge_finite_pole_iff j i good h8 hx hx0 b0 c0 hs).mpr S

end Padic

private theorem residue_quartic_units {p : ℕ} [Fact p.Prime] (good : (39270:ZMod p) ≠ 0)
    (j : Fin 3) :
    (finitePoleLeftValue j (0:ZMod p)) ≠ 0 ∧ (finitePoleRightValue j (0:ZMod p)) ≠ 0 := by
  have n3 : (3:ZMod p) ≠ 0 := finite_full_unit (n := 3) (k := 1) good (by decide)
  have n63 : (63:ZMod p) ≠ 0 := finite_full_unit (n := 63) (k := 2) good (by decide)
  have n960 : (960:ZMod p) ≠ 0 := finite_full_unit (n := 960) (k := 6) good (by decide)
  fin_cases j <;> simp [finitePoleLeftValue,finitePoleRightValue]
  · exact ⟨n3,n63⟩
  · exact ⟨n3,n960⟩
  · exact ⟨n63,n960⟩

theorem finite_pole_quartic_residue {R S U : ℚ} (q : CoupledQuartics R S U)
    {p : ℕ} (hp : p.Prime) (good : (39270:ZMod p) ≠ 0)
    (j : Fin 3) (hj : p ∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] j)) :
    ¬p ∣ R.den ∧
    ∃ b c : ZMod p, b ≠ 0 ∧ c ≠ 0 ∧
      (finitePoleQuarticCoeff j : ZMod p)*b^4=finitePoleLeftValue j 0 ∧
      (finitePoleQuarticCoeff j : ZMod p)*c^4=finitePoleRightValue j 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  have aux (z : ℚ) (dz : R.den=z.den) (hz : p ∣ z.num.natAbs) : ¬p ∣ R.den :=
    fun d => hp.not_dvd_one (z.reduced.gcd_eq_one ▸ Nat.dvd_gcd hz (dz ▸ d))
  have hd : ¬p ∣ R.den := by
    fin_cases j
    · exact aux R rfl hj
    · exact aux S ds hj
    · exact aux U du hj
  have r := quartic_numerator_residues q hp hd
  have roots : ∃ b c : ZMod p,
      (finitePoleQuarticCoeff j : ZMod p)*b^4=finitePoleLeftValue j 0 ∧
      (finitePoleQuarticCoeff j : ZMod p)*c^4=finitePoleRightValue j 0 := by
    fin_cases j
    · simpa [FourthPair,finitePoleQuarticCoeff,finitePoleLeftValue,finitePoleRightValue] using r.1 hj
    · simpa [FourthPair,finitePoleQuarticCoeff,finitePoleLeftValue,finitePoleRightValue] using r.2.1 hj
    · simpa [FourthPair,finitePoleQuarticCoeff,finitePoleLeftValue,finitePoleRightValue] using r.2.2 hj
  obtain ⟨b,c,eb,ec⟩ := roots
  obtain ⟨hL,hR⟩ := residue_quartic_units (p := p) good j
  exact ⟨hd,b,c,fun z => hL (by simp [z] at eb; exact eb.symm),
    fun z => hR (by simp [z] at ec; exact ec.symm),eb,ec⟩

/-- A noncolliding reduced lift gives the full local criterion at every good
prime dividing the indicated signed numerator. -/
theorem finite_pole_admissible_of_reduced {v t y R S U : ℚ}
    (lo : -25<v) (hi : v<25) (six : SixSquares v) (nc : v^2≠576)
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) {p : ℕ} (hp : p.Prime) (h8 : p%8=1)
    (hcoef : ¬p∣6545) (j : Fin 3)
    (hj : p ∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] j)) :
    FinitePoleAdmissible p j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have good := finite_pole_good_of_mod_eight hp h8 hcoef
  obtain ⟨hd,H⟩ := finite_pole_quartic_residue q hp good j hj
  obtain ⟨eq,_,_,T⟩ := FinitePole.tests_of_cover lo hi six nc h ht q
  have d0 : ((FinitePole.reduced R S U).D:ZMod p) ≠ 0 := by
    change ((R.den:ℤ):ZMod p) ≠ 0
    rw [Int.cast_natCast]
    exact fun e => hd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have phys := FinitePole.Coordinates.finite_square_classes eq T hp h8 d0
  have zero_num (n : ℤ) (hn : p ∣ n.natAbs) : (n : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr (Int.natCast_dvd.mpr hn)
  have sn : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  refine ⟨H,finite_pole_factor_classes h ht q hp h8 hcoef j hj,?_⟩
  fin_cases j
  · have s := sn.mul (phys.1 (zero_num R.num hj))
    change IsSquare (105:ZMod p)
    rw [show (-1:ZMod p)*(-945)=105*3^2 by norm_num] at s
    have d := s.div (IsSquare.sq (3:ZMod p))
    have n3 : (3:ZMod p) ≠ 0 := finite_full_unit (n := 3) (k := 1) good (by decide)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 n3)] at d
  · have s := sn.mul (phys.2.1 (zero_num S.num hj))
    change IsSquare (385:ZMod p)
    rwa [show (-1:ZMod p)*(-385)=385 by norm_num] at s
  · exact phys.2.2 (zero_num U.num hj)

#print axioms finite_pole_local_iff
#print axioms finite_pole_quartic_residue
#print axioms finite_pole_admissible_of_reduced

end MagicSquares.Witness.EdgeSieve
