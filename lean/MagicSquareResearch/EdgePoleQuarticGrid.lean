import MagicSquareResearch.EdgePoleQuarticHeight

/-! Full quartic height at a primitive center and the primitive root dividing any lift. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness MagicSquares.Witness.EdgeSieve

/-- At primitive height the other three projective coordinates accompany
the pole denominator. The equality retains the entire reduced height. -/
theorem primitive_quartic_coordinates {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (inj : (grid (((5*f:ℕ):ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j))
    (prim : Primitive (grid (((5*f:ℕ):ℤ)^2) a b))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner (5*f) u|=24/25) :
    ∃ R S U : ℚ, CoupledQuartics R S U ∧ 1409≤R.den ∧
      (∀ p : ℕ, p.Prime → p∣R.den → PolePrime p) ∧
      R.den<3*R.num.natAbs ∧ R.den<S.num.natAbs ∧ R.den<U.num.natAbs ∧
      let N := 1309*R.num^8-189*(R.den:ℤ)^8
      let m := 10*((R.den:ℤ)*R.num*S.num*U.num).natAbs^2
      f^2=m/m.gcd N.natAbs := by
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  have H := edge_to_six (show 0<5*f by omega) sq pair fixed
  rw [scaled_edge fp] at H
  obtain ⟨t,y,h,test⟩ := (six_iff_single_cover H.1 H.2.1).mp H.2.2
  obtain ⟨R,S,U,et,es,eu⟩ := single_cover_fourth_powers h test.1
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
  have divs (p : ℕ) (hp : p.Prime) (hd : p∣R.den) : PolePrime p := by
    obtain ⟨_,h8,s5,s7,s17,_⟩ := first_test_denominator_units h et q test.1 hp hd
    exact ⟨h8,s5,s7,s17,(exact_edge_denominator_prime h et q hp hd).2⟩
  have big := noncollision_on_quartics h et (noncollision fp ha hb pair fixed)
  let p := R.den.minFac
  have pp := Nat.minFac_prime (show R.den≠1 by omega)
  have pd := Nat.minFac_dvd R.den
  have minP := pole_prime_minimum pp (divs p pp pd)
  obtain ⟨ar,bs,cu⟩ := quartic_coordinate_sizes h et q
  exact ⟨R,S,U,q,minP.trans (Nat.le_of_dvd R.den_pos pd),divs,ar,bs,cu,
    (primitive_edge_den fp prim sq pair fixed).symm.trans (quartic_height h et q)⟩

/-- Reconstruct the primitive positive-edge representative of a grid with
either signed edge fixed. Its center root divides the original center root. -/
theorem primitive_edge_factor {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (inj : (grid (((5*f:ℕ):ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner (5*f) u|=24/25) :
    ∃ (g : ℕ) (A B : ℤ), 0<g ∧ g∣f ∧
      |normalizedCorner (5*g) (A+B)|=24/25 ∧
      Primitive (grid (((5*g:ℕ):ℤ)^2) A B) ∧
      (grid (((5*g:ℕ):ℤ)^2) A B).Injective2 ∧
      ∀ i j, PositiveSquare (grid (((5*g:ℕ):ℤ)^2) A B i j) := by
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  have H := edge_to_six (show 0<5*f by omega) sq pair fixed
  rw [scaled_edge fp] at H
  obtain ⟨g,A,B,gp,den,sum,_,prim,inj',squares⟩ :=
    (primitive_edge_iff H.1 H.2.1).mp ⟨H.2.2,noncollision fp ha hb pair fixed⟩
  have gd : g^2∣f^2 := by
    rw [←den,corner_den fp]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  refine ⟨g,A,B,gp,(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp gd,
    ?_,prim,inj',squares⟩
  have g0 : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
  rw [sum,normalizedCorner]
  push_cast
  rw [show 24*(g:ℚ)^2/(5*g)^2=24/25 by field_simp [g0]; ring,abs_of_pos (by norm_num)]

#print axioms primitive_edge_factor

#print axioms primitive_quartic_coordinates
end MagicSquareCenter.EdgePole
