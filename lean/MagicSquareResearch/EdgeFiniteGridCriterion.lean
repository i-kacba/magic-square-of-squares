import MagicSquareResearch.EdgeFiniteIntegralModel

/-! Equivalence with an actual primitive grid, with all cover coordinates eliminated. -/
namespace MagicSquares.Witness.EdgeSieve.FinitePole

open SmoothEdge
open MagicSquareCenter MagicSquareCenter.EdgePole

def reduced (R S U : ℚ) : Coordinates := ⟨R.num,S.num,U.num,R.den⟩

theorem reduced_companion {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) :
    let s := reduced R S U
    s.equations ∧ s.K≠0 ∧ (s.coord s.N)^2=625-v^2 := by
  let s := reduced R S U
  have eq : s.equations := coupled_integral_equations q
  obtain ⟨ra,sb,uc⟩ := quartic_coordinate_sizes h ht q
  have dn : (R.den:ℚ)≠0 := by exact_mod_cast R.den_ne_zero
  have nz (n : ℤ) (pos : 0<n.natAbs) : n≠0 := by intro z; simp [z] at pos
  have an := nz R.num (by omega)
  have bn := nz S.num (by omega)
  have cn := nz U.num (by omega)
  have kn : s.K≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by change (R.den:ℤ)≠0; exact_mod_cast R.den_ne_zero) an) bn) cn
  refine ⟨eq,kn,?_⟩
  have prod : 4*v^2*(t*(t+51)*(t+4851))=quartic t := by
    rw [←h.2.2.1,h.2.2.2.1]
    ring
  have E : 4*(t*(t+51)*(t+4851))*(625-v^2)=(t^2-247401)^2 := by
    unfold quartic at prod
    linear_combination -prod
  have eS : t+51=85*S^4 := by linear_combination ht+17*q.1
  have eU : t+4851=385*U^4 := by linear_combination ht+77*q.2
  rw [eS,eU,ht] at E
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  have e₁ := R.num_div_den.symm
  have e₂ := S.num_div_den.symm
  have e₃ := U.num_div_den.symm
  rw [←ds] at e₂
  rw [←du] at e₃
  conv at E => rw [e₁,e₂,e₃]
  field_simp [dn] at E
  have a0 : (R.num:ℚ)≠0 := by exact_mod_cast an
  have b0 : (S.num:ℚ)≠0 := by exact_mod_cast bn
  have c0 : (U.num:ℚ)≠0 := by exact_mod_cast cn
  change (((1309*R.num^8-189*(R.den:ℤ)^8:ℤ):ℚ)/((10*((R.den:ℤ)*R.num*S.num*U.num)^2:ℤ):ℚ))^2=_
  push_cast
  field_simp [dn,a0,b0,c0]
  linear_combination -E/1713481

theorem tests_of_cover {v t y R S U : ℚ} (lo : -25<v) (hi : v<25)
    (six : SixSquares v) (nc : v^2≠576)
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) :
    let s := reduced R S U
    s.equations ∧ s.K≠0 ∧ s.range ∧ s.tests := by
  let s := reduced R S U
  obtain ⟨eq,kn,circ⟩ := reduced_companion h ht q
  have vn : v≠0 := by
    rintro rfl
    exact seed_and_orbit_certificate.2.2.2.2.1 (six 2)
  have ran : s.range := by
    unfold Coordinates.range
    change 0<((reduced R S U).coord (reduced R S U).N)^2 ∧ _
    rw [circ]
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<25+v by linarith)],
      by nlinarith [sq_pos_of_ne_zero vn],fun e => nc (by linarith)⟩
  exact ⟨eq,kn,ran,(Coordinates.tests_iff_lift eq kn ran).mpr ⟨v,lo,hi,nc,circ,six⟩⟩

def Coordinates.integerRange (s : Coordinates) :=
  0<s.N^2 ∧ s.N^2<625*s.H^2 ∧ s.N^2≠49*s.H^2

theorem Coordinates.range_iff {s : Coordinates} (kn : s.K≠0) : s.range ↔ s.integerRange := by
  have hn : (s.H:ℚ)≠0 := by
    exact_mod_cast (show s.H≠0 from mul_ne_zero (by decide) (pow_ne_zero _ kn))
  have pos := sq_pos_of_ne_zero hn
  unfold range integerRange coord
  rw [div_pow,lt_div_iff₀ pos,div_lt_iff₀ pos,ne_eq,div_eq_iff (ne_of_gt pos),zero_mul]
  norm_cast

/-- Either physical edge, with either sign, at primitive or imprimitive height. -/
theorem exists_edge_iff_integer_tests :
    (∃ (e : ℕ) (a b u w : ℤ), 0<e ∧ EdgePair a b u w ∧
      |normalizedCorner e u|=24/25 ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ↔
      ∃ s : Coordinates, s.equations ∧ s.K≠0 ∧ s.integerRange ∧ s.tests := by
  constructor
  · rintro ⟨e,a,b,u,w,ep,pair,fixed,inj,sq⟩
    obtain ⟨f,_,rfl,_⟩ := center_pole_divisor ep inj sq pair fixed
    have fp : 0<f := by omega
    obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
    have H := edge_to_six ep sq pair fixed
    rw [scaled_edge fp] at H
    obtain ⟨t,y,h,test⟩ := (six_iff_single_cover H.1 H.2.1).mp H.2.2
    obtain ⟨R,S,U,et,es,eu⟩ := single_cover_fourth_powers h test.1
    have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
    obtain ⟨eq,kn,ran,T⟩ := tests_of_cover H.1 H.2.1 H.2.2 (noncollision fp ha hb pair fixed) h et q
    exact ⟨reduced R S U,eq,kn,(Coordinates.range_iff kn).mp ran,T⟩
  · rintro ⟨s,eq,kn,ran,T⟩
    obtain ⟨v,lo,hi,nc,_,six⟩ := (Coordinates.tests_iff_lift eq kn ((Coordinates.range_iff kn).mpr ran)).mp T
    obtain ⟨f,a,b,fp,_,sum,_,_,inj,sq⟩ := (primitive_edge_iff lo hi).mp ⟨six,nc⟩
    have f0 : (f:ℚ)≠0 := by exact_mod_cast fp.ne'
    refine ⟨5*f,a,b,a+b,a-b,by omega,Or.inl ⟨rfl,rfl⟩,?_,inj,sq⟩
    rw [sum,normalizedCorner]
    push_cast
    rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring,abs_of_pos (by norm_num)]

theorem collision_control :
    let s : Coordinates := ⟨1,2,2,1⟩
    s.equations ∧ s.K≠0 ∧ s.tests ∧ (s.coord s.N)^2=49 := by
  refine ⟨⟨by decide,by decide⟩,by decide,⟨⟨160,by decide⟩,⟨120,by decide⟩,⟨240,by decide⟩,⟨480,by decide⟩⟩,by norm_num [Coordinates.coord,Coordinates.H,Coordinates.K,Coordinates.N]⟩

#print axioms Coordinates.differences
#print axioms Coordinates.range_iff
#print axioms reduced_companion
#print axioms tests_of_cover
#print axioms exists_edge_iff_integer_tests
#print axioms collision_control
end MagicSquares.Witness.EdgeSieve.FinitePole
