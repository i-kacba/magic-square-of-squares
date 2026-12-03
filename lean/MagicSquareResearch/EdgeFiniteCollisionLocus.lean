import MagicSquareResearch.EdgeFiniteGridCriterion

/-! The integer square conditions themselves impose nonzero denominators and the open real interval. -/
namespace MagicSquares.Witness.EdgeSieve.FinitePole

open MagicSquareCenter MagicSquareCenter.EdgePole

theorem Coordinates.automatic_range {s : Coordinates} (eq : s.equations) (T : s.tests)
    (nc : s.N^2≠49*s.H^2) : s.K≠0 ∧ s.integerRange := by
  have kn : s.K≠0 := by
    intro z
    obtain ⟨i,ei⟩ := T.1.exists_sq
    obtain ⟨j,ej⟩ := T.2.1.exists_sq
    rw [z] at ei ej
    have H : s.N=0 := by nlinarith [sq_nonneg i,sq_nonneg j]
    exact nc (by simp [H,Coordinates.H,z])
  obtain ⟨b2,_⟩ := Coordinates.differences eq kn
  obtain ⟨ta,tb,tm,_⟩ := (Coordinates.integral_tests_iff kn).mp T
  have low : 0<(s.coord s.N)^2 := by
    apply sq_pos_of_ne_zero
    intro zero
    rw [zero] at b2
    have bad : ¬IsSquare (51:ℚ) := by decide +kernel
    exact bad ((isSquare_iff_exists_sq _).mpr ⟨s.coord s.M,by simpa using b2.symm⟩)
  have both := mul_nonneg ta.nonneg tb.nonneg
  have bound : (s.coord s.N)^2≤625 := by nlinarith only [both]
  have upper : (s.coord s.N)^2<625 := by
    apply lt_of_le_of_ne bound
    intro endpt
    have mpos : 0 ≤ s.coord s.M := by
      unfold Coordinates.coord Coordinates.H Coordinates.M
      positivity
    have bm : s.coord s.M=26 := by nlinarith only [b2,endpt,mpos]
    have bad : ¬IsSquare (52:ℚ) := by decide +kernel
    rw [bm] at tm
    exact bad (by convert tm using 1 <;> norm_num)
  obtain ⟨small,large,_⟩ := (Coordinates.range_iff kn).mp (show s.range from ⟨low,upper,by
    intro eq49
    have nz : (s.H:ℚ)≠0 := by exact_mod_cast (show s.H≠0 from mul_ne_zero (by decide) (pow_ne_zero _ kn))
    unfold Coordinates.coord at eq49
    rw [div_pow,div_eq_iff (pow_ne_zero _ nz)] at eq49
    exact nc (by exact_mod_cast eq49)⟩)
  exact ⟨kn,small,large,nc⟩

/-- Only the collision polynomial needs to be removed from the integral locus. -/
theorem exists_edge_iff_noncollision :
    (∃ (e : ℕ) (a b u w : ℤ), 0<e ∧ EdgePair a b u w ∧
      |normalizedCorner e u|=24/25 ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ↔
      ∃ s : Coordinates, s.equations ∧ s.tests ∧ s.N^2≠49*s.H^2 := by
  rw [exists_edge_iff_integer_tests]
  constructor
  · rintro ⟨s,eq,_,ran,T⟩
    exact ⟨s,eq,T,ran.2.2⟩
  · rintro ⟨s,eq,T,nc⟩
    obtain ⟨kn,ran⟩ := Coordinates.automatic_range eq T nc
    exact ⟨s,eq,kn,ran,T⟩

/-- Factor the collision condition after eliminating both fourth powers. -/
theorem Coordinates.collision_factors {s : Coordinates} (eq : s.equations) :
    s.N^2-49*s.H^2=(s.A^4-s.D^4)*(1309*s.A^4-189*s.D^4)*
      (1309*s.A^8+1302*s.A^4*s.D^4+189*s.D^8) := by
  obtain ⟨hb,hc⟩ := eq
  unfold N H K
  linear_combination 196*s.A^4*s.D^4*((77*s.A^4+3*s.D^4)*hc+5*s.C^4*hb)

theorem Coordinates.collision_iff_diagonal {s : Coordinates} (eq : s.equations) :
    s.N^2=49*s.H^2 ↔ s.A^2=s.D^2 := by
  rw [←sub_eq_zero,collision_factors eq]
  have equal_of_four (e : s.A^4=s.D^4) : s.A^2=s.D^2 := by
    have H : (s.A^2)^2=(s.D^2)^2 := by simpa [←pow_mul] using e
    exact (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp H
  constructor
  · intro zero
    rcases mul_eq_zero.mp zero with ab|c
    · rcases mul_eq_zero.mp ab with a|b
      · exact equal_of_four (sub_eq_zero.mp a)
      · by_cases d : s.D=0
        · rw [d] at b ⊢
          simp_all
        · have bad : ¬IsSquare (27/187:ℚ) := by decide +kernel
          exfalso
          apply bad
          refine (isSquare_iff_exists_sq _).mpr ⟨((s.A:ℚ)/(s.D:ℚ))^2,?_⟩
          have E := congrArg (fun z : ℤ => (z:ℚ)) b
          push_cast at E
          field_simp [show (s.D:ℚ)≠0 by exact_mod_cast d]
          linear_combination -E/7
    · have ha : 0 ≤ s.A^8 := by positivity
      have hd : 0 ≤ s.D^8 := by positivity
      have had : 0 ≤ s.A^4*s.D^4 := by positivity
      have za : s.A^8=0 := by linarith only [ha,hd,had,c]
      have zd : s.D^8=0 := by linarith only [ha,hd,had,c]
      simp_all
  · intro equal
    have four := congrArg (fun x : ℤ => x^2) equal
    have diff : s.A^4-s.D^4=0 := sub_eq_zero.mpr (by simpa [←pow_mul] using four)
    simp [diff]

/-- A nontrivial point differs from the diagonal in just one coordinate test. -/
theorem exists_edge_iff_off_diagonal :
    (∃ (e : ℕ) (a b u w : ℤ), 0<e ∧ EdgePair a b u w ∧
      |normalizedCorner e u|=24/25 ∧ (grid ((e:ℤ)^2) a b).Injective2 ∧
      ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) ↔
      ∃ s : Coordinates, s.equations ∧ s.tests ∧ s.A^2≠s.D^2 := by
  rw [exists_edge_iff_noncollision]
  apply exists_congr
  intro s
  apply and_congr_right
  intro eq
  rw [ne_eq,Coordinates.collision_iff_diagonal eq]

#print axioms Coordinates.collision_factors
#print axioms Coordinates.collision_iff_diagonal
#print axioms exists_edge_iff_off_diagonal
#print axioms Coordinates.automatic_range
#print axioms exists_edge_iff_noncollision
end MagicSquares.Witness.EdgeSieve.FinitePole
