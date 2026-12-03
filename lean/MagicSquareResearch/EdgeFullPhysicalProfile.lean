import MagicSquareResearch.EdgeFullPhysicalInfinity
import MagicSquareResearch.EdgeFinitePoleFullControls
import MagicSquareResearch.EdgeFinitePrimeProfile

/-! Full finite and infinite prime bounds on the original physical board. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness.EdgeSieve MagicSquares.Witness.EdgeSieve.FinitePole

def fullPhysicalBlock (R S U : ℚ) (i : Fin 4) : ℕ :=
  ![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2] i

def fullPhysicalMinimum (i : Fin 4) : ℕ := ![1409,3049,19441,12289] i

def fullPhysicalCenterBound : ℕ := 5*(1409*3049*19441*12289)

theorem full_physical_center_bound_value : fullPhysicalCenterBound=5131845421162045 := by
  decide +kernel

/-- At every scale the primitive height product divides the original center
root after the factor of five. Every prime of every block has the stated bound. -/
def HasFullPhysicalBlocks (e : ℕ) : Prop :=
  ∃ (f : ℕ) (R S U : ℚ), (5*f)∣e ∧ CoupledQuartics R S U ∧
    f=fullPhysicalBlock R S U 0 * fullPhysicalBlock R S U 1 *
      fullPhysicalBlock R S U 2 * fullPhysicalBlock R S U 3 ∧
    (∀ i, 1<fullPhysicalBlock R S U i) ∧
    Pairwise (fun i j => (fullPhysicalBlock R S U i).Coprime (fullPhysicalBlock R S U j)) ∧
    ∀ i p, p.Prime → p∣fullPhysicalBlock R S U i →
      p∣e ∧ p%8=1 ∧ fullPhysicalMinimum i≤p

theorem full_physical_blocks_of_grid {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    HasFullPhysicalBlocks e := by
  obtain ⟨f,_,rfl,_⟩ := center_pole_divisor he inj sq pair fixed
  have fp : 0<f := by omega
  obtain ⟨g,A,B,gp,dg,ed,pr,gi,gs⟩ := primitive_edge_factor fp inj sq pair fixed
  have PP : EdgePair A B (A+B) (A-B) := Or.inl ⟨rfl,rfl⟩
  have H := edge_to_six (show 0<5*g by omega) gs PP ed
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
  have minP := full_infinity_minimum_of_pole_prime (Nat.minFac_prime (show R.den≠1 by omega))
    (poles _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _))
  have Dmin := minP.trans (Nat.le_of_dvd R.den_pos (Nat.minFac_dvd _))
  obtain ⟨szA,szB,szC⟩ := quartic_coordinate_sizes h et q
  have od : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra ne
    exact (by decide : ¬2%8=1) (poles 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))).1
  obtain ⟨bs,cu,cop⟩ := coupled_integer_blocks q od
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
  refine ⟨g,R,S,U,Nat.mul_dvd_mul_left 5 dg,q,prod,big,cop,?_⟩
  intro i p hp pd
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

/-- The arithmetic consequence visible at the original center: four distinct
prime divisors in their block order, as well as divisibility by five. -/
def HasFullPhysicalPrimes (e : ℕ) : Prop :=
  5∣e ∧ fullPhysicalCenterBound≤e ∧
    ∃ P : Fin 4 → ℕ, Function.Injective P ∧ ∀ i,
      (P i).Prime ∧ P i∣e ∧ P i%8=1 ∧ fullPhysicalMinimum i≤P i

theorem full_physical_profile {e : ℕ} (he : 0<e) (H : HasFullPhysicalBlocks e) :
    HasFullPhysicalPrimes e := by
  obtain ⟨f,R,S,U,hd,_,prod,big,cop,all⟩ := H
  let X := fullPhysicalBlock R S U
  let P (i : Fin 4) := (X i).minFac
  have greater (i : Fin 4) : 1<X i := big i
  have pp (i : Fin 4) : (P i).Prime := Nat.minFac_prime (ne_of_gt (greater i))
  have pd (i : Fin 4) : P i∣X i := Nat.minFac_dvd _
  have attrs (i : Fin 4) := all i (P i) (pp i) (pd i)
  have inject : Function.Injective P := by
    intro i j eq
    by_contra ne
    have H : P i∣(X i).gcd (X j) := Nat.dvd_gcd (pd i) (eq ▸ pd j)
    exact (pp i).not_dvd_one ((cop ne).gcd_eq_one ▸ H)
  have sizes (i : Fin 4) : fullPhysicalMinimum i≤X i :=
    (attrs i).2.2.trans (Nat.le_of_dvd (Nat.zero_lt_one.trans (greater i)) (pd i))
  have small : 1409*3049*19441*12289 ≤ f := by
    rw [prod]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sizes 0) (sizes 1)) (sizes 2)) (sizes 3)
  refine ⟨(dvd_mul_right ..).trans hd,?_,P,inject,?_⟩
  · exact Nat.mul_le_mul_left 5 small |>.trans (Nat.le_of_dvd he hd)
  · intro i
    exact ⟨pp i,(attrs i).1,(attrs i).2⟩

private theorem normalize_original_board {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (sq : ∀ i j, PositiveSquare (g i j)) :
    0<e ∧ g=grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) := by
  have he : 0<e := by
    have pos := (sq 1 1).1
    rw [center] at pos
    by_contra! h
    have z : e=0 := by omega
    simp [z] at pos
  exact ⟨he,((lines_iff g s).mp lines).2.trans
    (congrArg (fun m => grid m (g 0 0-g 1 1) (g 0 2-g 1 1)) center)⟩

/-- The quantifier over block primes applies to the actual input board,
even when its common square scale has not been removed. -/
theorem full_physical_blocks_of_board {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} {u w : ℤ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0-g 1 1) (g 0 2-g 1 1) u w)
    (fixed : |normalizedCorner e u|=24/25) : HasFullPhysicalBlocks e := by
  obtain ⟨he,normal⟩ := normalize_original_board lines center sq
  have squares : ∀ i j, PositiveSquare
      (grid ((e:ℤ)^2) (g 0 0-g 1 1) (g 0 2-g 1 1) i j) := by rw [←normal]; exact sq
  exact full_physical_blocks_of_grid he (normal ▸ distinct) squares pair fixed

theorem full_physical_profile_of_board {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} {u w : ℤ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0-g 1 1) (g 0 2-g 1 1) u w)
    (fixed : |normalizedCorner e u|=24/25) : HasFullPhysicalPrimes e := by
  have he := (normalize_original_board lines center sq).1
  exact full_physical_profile he (full_physical_blocks_of_board lines center distinct sq pair fixed)

theorem full_physical_center_lower_bound {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} {u w : ℤ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0-g 1 1) (g 0 2-g 1 1) u w)
    (fixed : |normalizedCorner e u|=24/25) : 5131845421162045≤e := by
  have H := full_physical_profile_of_board lines center distinct sq pair fixed
  simpa only [full_physical_center_bound_value] using H.2.1

theorem four_large_primes_of_missing_full_physical_profile {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (missing : ¬HasFullPhysicalPrimes e) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧
      p∣|(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(e:ℚ)^2|.num.natAbs := by
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  obtain ⟨he,normal⟩ := normalize_original_board lines center sq
  have inj := normal ▸ distinct
  have squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by rw [←normal]; exact sq
  have ex (u w : ℤ) (pair : EdgePair a b u w) : ¬|normalizedCorner e u|=24/25 :=
    fun H => missing (full_physical_profile he (full_physical_blocks_of_grid he inj squares pair H))
  apply MagicSquareCorner.four_offset_large_prime_of_edge_exclusion he inj squares
  rintro (edge|edge)
  · apply ex (a+b) (a-b) (Or.inl ⟨rfl,rfl⟩)
    simpa [a,b,normalizedCorner,add_div] using edge
  · apply ex (a-b) (a+b) (Or.inr ⟨rfl,rfl⟩)
    simpa [a,b,normalizedCorner,sub_div] using edge

theorem four_large_primes_below_full_physical_bound {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (small : e<5131845421162045) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧
      p∣|(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(e:ℚ)^2|.num.natAbs := by
  apply four_large_primes_of_missing_full_physical_profile lines center distinct sq _ j
  intro H
  exact (not_le_of_gt small) (by simpa only [full_physical_center_bound_value] using H.2.1)

#print axioms full_physical_blocks_of_grid
#print axioms full_physical_profile
#print axioms full_physical_blocks_of_board
#print axioms full_physical_profile_of_board
#print axioms full_physical_center_lower_bound
#print axioms four_large_primes_of_missing_full_physical_profile
#print axioms four_large_primes_below_full_physical_bound

end MagicSquareCenter.EdgePole
