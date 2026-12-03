import MagicSquareResearch.EdgeFiniteGridCriterion
import MagicSquareResearch.EdgeFiniteSquareClasses
import MagicSquareResearch.EdgeFinitePrimeMinima

/-! Prime support of the center on either physical 24/25 edge. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness.EdgeSieve MagicSquares.Witness.EdgeSieve.FinitePole

theorem physical_prime_bounds {R S U : ℚ} (q : CoupledQuartics R S U)
    (tests : (reduced R S U).tests)
    (pole : ∀ p : ℕ, p.Prime → p∣R.den → PolePrime p)
    {p : ℕ} (hp : p.Prime) (res : p%8=1) :
    (p∣R.den → 1409≤p) ∧ (p∣R.num.natAbs → 3049≤p) ∧
    (p∣S.num.natAbs → 4441≤p) ∧ (p∣U.num.natAbs → 3137≤p) := by
  obtain ⟨ds,du⟩ := coupled_common_denominator q
  have eq : (reduced R S U).equations := coupled_integral_equations q
  have promote (z : ℚ) (dz : R.den=z.den) (hz : p∣z.num.natAbs) : ¬p∣R.den :=
    fun d => hp.not_dvd_one (z.reduced.gcd_eq_one ▸ Nat.dvd_gcd hz (dz ▸ d))
  have classes (hd : ¬p∣R.den) :=
    Coordinates.finite_square_classes eq tests hp res (by
      change ((R.den:ℤ):ZMod p)≠0
      rw [Int.cast_natCast]
      exact fun z => hd ((ZMod.natCast_eq_zero_iff R.den p).mp z))
  have zero (n : ℤ) (hd : p∣n.natAbs) : (n:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr (Int.natCast_dvd.mpr hd)
  obtain ⟨a,b,c⟩ := finite_prime_minima hp res
  refine ⟨fun d => pole_prime_minimum hp (pole p hp d),?_,?_,?_⟩
  · intro d
    have H := promote R rfl d
    exact a ((quartic_numerator_residues q hp H).1 d) ((classes H).1 (zero _ d))
  · intro d
    have H := promote S ds d
    exact b ((quartic_numerator_residues q hp H).2.1 d) ((classes H).2.1 (zero _ d))
  · intro d
    have H := promote U du d
    exact c ((quartic_numerator_residues q hp H).2.2 d) ((classes H).2.2 (zero _ d))

def HasFiniteEdgePrimes (e : ℕ) : Prop :=
  5∣e ∧ 5*(1409*3049*4441*3137)≤e ∧ ∃ P : Fin 4 → ℕ, Function.Injective P ∧ ∀ i,
      (P i).Prime ∧ P i∣e ∧ P i%8=1 ∧ ![1409,3049,4441,3137] i ≤ P i

/-- Four distinct prime divisors with their respective lower bounds,
in the order D, |A|, |B|/2, |C|/2. -/
theorem finite_edge_prime_profile {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    HasFiniteEdgePrimes e := by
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
  have minP := pole_prime_minimum (Nat.minFac_prime (show R.den≠1 by omega))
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
  let X : Fin 4 → ℕ := ![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2]
  let P (i : Fin 4) := (X i).minFac
  have big (i : Fin 4) : 1<X i := by fin_cases i <;> dsimp [X] <;> omega
  have pf (i) : (P i).Prime := Nat.minFac_prime (by have := big i; omega)
  have pd (i) : P i∣X i := Nat.minFac_dvd _
  have xd (i : Fin 4) : X i∣g := by
    rw [prod]
    fin_cases i <;> dsimp [X]
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..
  have inject : Function.Injective P := by
    intro i j eq
    by_contra ne
    have H : P i∣(X i).gcd (X j) := Nat.dvd_gcd (pd i) (eq ▸ pd j)
    exact (pf i).not_dvd_one ((cop ne).gcd_eq_one ▸ H)
  let m : Fin 4 → ℕ := ![1409,3049,4441,3137]
  have threshold (i : Fin 4) : m i ≤ P i := by
    have res := split (P i) (pf i) ((pd i).trans (xd i))
    obtain ⟨d,a',b',c'⟩ := physical_prime_bounds q tests poles (pf i) res
    have rel := pd i
    fin_cases i
    · exact d rel
    · exact a' rel
    · exact b' (rel.trans (Nat.div_dvd_of_dvd bs))
    · exact c' (rel.trans (Nat.div_dvd_of_dvd cu))
  have sizes (i : Fin 4) : m i ≤ X i :=
    (threshold i).trans (Nat.le_of_dvd (by have := big i; omega) (pd i))
  have small : 1409*3049*4441*3137 ≤ g := by
    rw [prod]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sizes 0) (sizes 1)) (sizes 2)) (sizes 3)
  refine ⟨dvd_mul_right ..,Nat.mul_le_mul_left 5 (small.trans (Nat.le_of_dvd fp dg)),P,inject,?_⟩
  intro i
  have pg := (pd i).trans (xd i)
  exact ⟨pf i,(pg.trans dg).trans (dvd_mul_left ..),split (P i) (pf i) pg,threshold i⟩

theorem four_large_primes_of_missing_finite_profile {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (missing : ¬HasFiniteEdgePrimes e) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧
      p∣|(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(e:ℚ)^2|.num.natAbs := by
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  have he : 0<e := by
    have pos := (sq 1 1).1
    rw [center] at pos
    by_contra! h
    have z : e=0 := by omega
    simp [z] at pos
  have normal : g=grid ((e:ℤ)^2) a b :=
    ((lines_iff g s).mp lines).2.trans (congrArg (fun m => grid m a b) center)
  have inj := normal ▸ distinct
  have squares : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j) := by rw [←normal]; exact sq
  have ex (u w : ℤ) (pair : EdgePair a b u w) : ¬|normalizedCorner e u|=24/25 :=
    fun h => missing (finite_edge_prime_profile he inj squares pair h)
  apply MagicSquareCorner.four_offset_large_prime_of_edge_exclusion he inj squares
  rintro (edge|edge)
  · apply ex (a+b) (a-b) (Or.inl ⟨rfl,rfl⟩)
    simpa [normalizedCorner,add_div] using edge
  · apply ex (a-b) (a+b) (Or.inr ⟨rfl,rfl⟩)
    simpa [normalizedCorner,sub_div] using edge

#print axioms physical_prime_bounds
#print axioms finite_edge_prime_profile
#print axioms four_large_primes_of_missing_finite_profile
end MagicSquareCenter.EdgePole
