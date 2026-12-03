import MagicSquareResearch.EdgeQuarticJointHeight
import MagicSquareResearch.EdgeBinaryQuarticMinimalArithmetic

/-! The prime window and six-prime obstruction at the same primitive height. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness.EdgeSieve MagicSquares.Witness.EdgeSieve.FinitePole

private theorem split_support_of_four_prime_blocks {g : ℕ} (X : Fin 4 → ℕ)
    (prod : g=X 0*X 1*X 2*X 3) (prime : ∀ i, (X i).Prime) :
    (splitPrimeFactors (5*g)).toFinset.card ≤ 5 := by
  have sub : (splitPrimeFactors (5*g)).toFinset ⊆ (5*g).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  have mul_bound {m n : ℕ} (hm : m≠0) (hn : n≠0) :
      (m*n).primeFactors.card ≤ m.primeFactors.card+n.primeFactors.card := by
    rw [Nat.primeFactors_mul hm hn]
    exact Finset.card_union_le _ _
  have one (i : Fin 4) : (X i).primeFactors.card=1 := by rw [(prime i).primeFactors]; simp
  have five : (5:ℕ).primeFactors.card=1 := by rw [Nat.prime_five.primeFactors]; simp
  have n (i : Fin 4) : X i≠0 := (prime i).ne_zero
  have H := mul_bound (n 0) (n 1)
  have I := mul_bound (mul_ne_zero (n 0) (n 1)) (n 2)
  have J := mul_bound (mul_ne_zero (mul_ne_zero (n 0) (n 1)) (n 2)) (n 3)
  have K := mul_bound (by decide : (5:ℕ)≠0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (n 0) (n 1)) (n 2)) (n 3))
  have L := Finset.card_le_card sub
  simp only [one,five] at H I J K
  rw [prod] at L ⊢
  omega

private theorem quartic_six_prime_height_of_grid {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    10^22 ≤ e := by
  by_contra! window
  obtain ⟨f,_,rfl,_⟩ := center_pole_divisor he inj sq pair fixed
  have fp : 0<f := by omega
  obtain ⟨g,A,B,gp,dg,ed,pr,gi,gs⟩ := primitive_edge_factor fp inj sq pair fixed
  have ep : 0<5*g := Nat.mul_pos (by decide) gp
  have PP : EdgePair A B (A+B) (A-B) := Or.inl ⟨rfl,rfl⟩
  have sp := EdgeBinaryQuartic.six_split_primes_all_scales_of_24_25 ep gi gs false
    (by simpa [EdgeBinaryQuartic.edgeIndex,directions] using ed)
  -- Keep the primitive board of this profile in scope, including the
  -- equality between its cofactor and the product of the chosen blocks.
  have H := edge_to_six ep gs PP ed
  rw [scaled_edge gp] at H
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff gs).mp gi
  have nc := noncollision gp ha hb PP ed
  obtain ⟨t,y,h,test⟩ := (six_iff_single_cover H.1 H.2.1).mp H.2.2
  obtain ⟨R,S,U,et,es,eu⟩ := single_cover_fourth_powers h test.1
  have q : CoupledQuartics R S U := ⟨by linear_combination (es-et)/17,by linear_combination (eu-et)/77⟩
  have tests := (tests_of_cover H.1 H.2.1 H.2.2 nc h et q).2.2.2
  have poles (p : ℕ) (hp : p.Prime) (pd : p∣R.den) : PolePrime p := by
    obtain ⟨_,h8,s5,s7,s17,_⟩ := first_test_denominator_units h et q test.1 hp pd
    exact ⟨h8,s5,s7,s17,(exact_edge_denominator_prime h et q hp pd).2⟩
  have bigD := noncollision_on_quartics h et nc
  have dp := Nat.minFac_prime bigD.ne'
  have dd := Nat.minFac_dvd R.den
  have Dmin := (full_infinity_minimum_of_pole_prime dp (poles _ dp dd)).trans
    (Nat.le_of_dvd R.den_pos dd)
  obtain ⟨szA,szB,szC⟩ := quartic_coordinate_sizes h et q
  have od : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra ne
    exact (by decide : ¬2%8=1) (poles 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))).1
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks q od
  have height := (primitive_edge_den gp pr gs PP ed).symm.trans (quartic_height h et q)
  have prod := quartic_root_product height (coupled_integer_content q od) bs cu
  have split := (primitive_fifth_support gp pr gs PP ed).1
  let X := fullPhysicalBlock R S U
  have big (i : Fin 4) : 1<X i := by fin_cases i <;> dsimp [X,fullPhysicalBlock] <;> omega
  have xd (i : Fin 4) : X i∣g := by
    rw [prod]
    fin_cases i <;> dsimp [X,fullPhysicalBlock]
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..
  have all (i : Fin 4) (p : ℕ) (hp : p.Prime) (pd : p∣X i) :
      p∣5*f ∧ p%8=1 ∧ fullPhysicalMinimum i≤p := by
    have pg := pd.trans (xd i)
    have res := split p hp pg
    refine ⟨(pg.trans dg).trans (dvd_mul_left ..),res,?_⟩
    obtain ⟨_,prevA,prevB,prevC⟩ := physical_prime_bounds q tests poles hp res
    have finite_min (k : Fin 3) (hk : p∣ (![R.num.natAbs,S.num.natAbs,U.num.natAbs] k)) :
        finitePoleFullMinimum k ≤ p := by
      have large : 77<p := by
        fin_cases k
        · have := prevA hk
          omega
        · have := prevB hk
          omega
        · have := prevC hk
          omega
      have hcoef := full_physical_coefficients hp large
      exact (finite_pole_full_isLeast k).2 ⟨hp,res,hcoef,
        finite_pole_admissible_of_reduced H.1 H.2.1 H.2.2 nc h et q hp res hcoef k hk⟩
    fin_cases i
    · exact full_infinity_minimum_of_pole_prime hp (poles p hp pd)
    · exact finite_min 0 pd
    · exact finite_min 1 (pd.trans (Nat.div_dvd_of_dvd bs))
    · exact finite_min 2 (pd.trans (Nat.div_dvd_of_dvd cu))
  have prime := (quartic_height_and_prime_window_of_blocks he g R S U
    (Nat.mul_dvd_mul_left 5 dg) q prod big all).2 window
  have upper := split_support_of_four_prime_blocks X prod prime
  omega

/-- A magic square of distinct positive squares with an absolute normalized
edge of 24/25 has original center root at least 10^22, at every scale. -/
theorem quartic_six_prime_height_of_board {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} {u w : ℤ} (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0-g 1 1) (g 0 2-g 1 1) u w)
    (fixed : |normalizedCorner e u|=24/25) : 10^22 ≤ e := by
  have ep := (sq 1 1).1
  rw [center] at ep
  have he : 0<e := by
    by_contra! h
    have z : e=0 := by omega
    simp [z] at ep
  have normal : g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) :=
    ((lines_iff g s).mp lines).2.trans
      (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)
  have squares : ∀ i j, PositiveSquare
      (grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) i j) := by
    rw [←normal]
    exact sq
  exact quartic_six_prime_height_of_grid he (normal ▸ distinct) squares pair fixed

#print axioms quartic_six_prime_height_of_board

end MagicSquareCenter.EdgePole
