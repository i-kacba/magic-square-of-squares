import MagicSquareResearch.EdgePoleQuarticFactors
import MagicSquareResearch.EdgePoleIntegerContent
import MagicSquareResearch.EdgePoleNumeratorPrimes

/-! Prime support forced by one normalized edge at 24/25. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness.EdgeSieve

theorem primitive_edge_product {f : ℕ} {a b u w : ℤ} (fp : 0<f)
    (inj : (grid (((5*f:ℕ):ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j))
    (prim : Primitive (grid (((5*f:ℕ):ℤ)^2) a b))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner (5*f) u|=24/25) :
    ∃ R S U : ℚ, CoupledQuartics R S U ∧ 1409≤R.den ∧
      R.den<3*R.num.natAbs ∧ R.den<S.num.natAbs ∧ R.den<U.num.natAbs ∧
      f=R.den*R.num.natAbs*(S.num.natAbs/2)*(U.num.natAbs/2) ∧
      Pairwise (fun i j : Fin 4 =>
        (![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2] i).Coprime
        (![R.den,R.num.natAbs,S.num.natAbs/2,U.num.natAbs/2] j)) ∧
      ∀ p : ℕ, p.Prime → p∣R.den → PolePrime p := by
  obtain ⟨R,S,U,q,pole,primes,A,B,C,height⟩ :=
    primitive_quartic_coordinates fp inj sq prim pair fixed
  have odd : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra ne
    have d : 2∣R.den := Nat.dvd_of_mod_eq_zero (by omega)
    exact (by decide : ¬2%8=1) (primes 2 (by decide) d).1
  obtain ⟨bs,cu,cop⟩ := coupled_integer_blocks q odd
  exact ⟨R,S,U,q,pole,A,B,C,quartic_root_product height (coupled_integer_content q odd) bs cu,cop,primes⟩

def HasEdgePrimes (e : ℕ) : Prop :=
  5∣e ∧ ∃ P : Fin 4 → ℕ, Function.Injective P ∧ ∀ i,
      (P i).Prime ∧ P i∣e ∧ P i%8=1 ∧ ![1409,17,521,41] i ≤ P i

/-- Four distinct prime divisors with their respective lower bounds,
in the order D, |A|, |B|/2, |C|/2. -/
theorem edge_prime_profile {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    HasEdgePrimes e := by
  obtain ⟨f,_,rfl,_⟩ := center_pole_divisor he inj sq pair fixed
  have fp : 0<f := by omega
  obtain ⟨g,A,B,gp,dg,ed,pr,gi,gs⟩ := primitive_edge_factor fp inj sq pair fixed
  have PP : EdgePair A B (A+B) (A-B) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨R,S,U,q,Dmin,szA,szB,szC,prod,cop,poles⟩ := primitive_edge_product gp gi gs pr PP ed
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
  have od : Odd R.den := by
    apply Nat.odd_iff.mpr
    by_contra ne
    exact (by decide : ¬2%8=1) (poles 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))).1
  obtain ⟨bs,cu,_⟩ := coupled_integer_blocks q od
  refine ⟨dvd_mul_right ..,P,inject,?_⟩
  intro i
  have pg := (pd i).trans (xd i)
  have res := split (P i) (pf i) pg
  refine ⟨pf i,(pg.trans dg).trans (dvd_mul_left ..),res,?_⟩
  obtain ⟨d,a',b',c'⟩ := quartic_prime_bounds q poles (pf i) res
  have rel := pd i
  fin_cases i
  · exact d rel
  · exact a' rel
  · exact b' (rel.trans (Nat.div_dvd_of_dvd bs))
  · exact c' (rel.trans (Nat.div_dvd_of_dvd cu))

private theorem four_of_profile {e : ℕ} (he : 0<e) (H : HasEdgePrimes e) : 4≤(oneModEight e).card := by
  obtain ⟨_,P,inject,profile⟩ := H
  have incl : Finset.univ.image P ⊆ oneModEight e := by
    intro p mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨hp,dvd,mod,_⟩ := profile i
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd,he.ne'⟩,mod⟩
  have H := Finset.card_le_card incl
  simpa [Finset.card_image_of_injective _ inject] using H

/-- At every scale a distinct square grid with this edge needs the prime
5 and at least four further, distinct primes congruent to 1 modulo 8. -/
theorem edge_five_prime_support {e : ℕ} {a b u w : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (pair : EdgePair a b u w) (fixed : |normalizedCorner e u|=24/25) :
    5∣e ∧ 4≤(oneModEight e).card := by
  have prof := edge_prime_profile he inj sq pair fixed
  exact ⟨prof.1,four_of_profile he prof⟩

theorem four_large_primes_of_missing_profile {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (missing : ¬HasEdgePrimes e) (j : Fin 4) :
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
    fun h => missing (edge_prime_profile he inj squares pair h)
  apply MagicSquareCorner.four_offset_large_prime_of_edge_exclusion he inj squares
  rintro (edge|edge)
  · apply ex (a+b) (a-b) (Or.inl ⟨rfl,rfl⟩)
    simpa [normalizedCorner,add_div] using edge
  · apply ex (a-b) (a+b) (Or.inr ⟨rfl,rfl⟩)
    simpa [normalizedCorner,sub_div] using edge

theorem four_large_primes_of_small_support {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (few : (oneModEight e).card<4) (j : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧
      p∣|(directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(e:ℚ)^2|.num.natAbs := by
  apply four_large_primes_of_missing_profile lines center distinct sq _ j
  intro H
  have he : 0<e := by
    obtain ⟨h,_⟩ := sq 1 1
    rw [center] at h
    by_contra! contra
    have z : e=0 := by omega
    simp [z] at h
  exact (Nat.not_le_of_lt few) (four_of_profile he H)

#print axioms four_large_primes_of_missing_profile
#print axioms edge_prime_profile

#print axioms primitive_edge_product
#print axioms edge_five_prime_support
#print axioms four_large_primes_of_small_support
end MagicSquareCenter.EdgePole
