import MagicSquareResearch.MixedPhaseDenominatorGCD

/-! Detect the prime rows with a strictly intermediate non-midpoint index without
factoring the Gaussian words. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords

variable {e : ℕ} {a b : ℤ} (he : 0<e)
  (prim : Primitive (grid ((e:ℤ)^2) a b))
  (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
  (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
  (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
  (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)

include he prim sq norm bound fit in
theorem binary_row_iff_overlap_zero (i : e.primeFactors) :
    (∀ l, idx i l=0 ∨ idx i l=e.factorization i ∨ idx i l=2*e.factorization i) ↔
      (denominatorOverlap (offsetDens e a b)).factorization i=0 := by
  obtain ⟨j,H,others⟩ := physical_overlap_at_prime he prim sq π idx norm bound fit i
  rw [H]
  have bd := bound i j
  constructor
  · intro binary
    rcases binary j with h|h|h <;> rw [h] <;> omega
  · intro Z l
    by_cases h : l=j
    · subst l
      omega
    · rcases others l h with z|f
      · exact Or.inl z
      · exact Or.inr (Or.inr f)

theorem overlap_dvd_center_sq (he : 0<e) (prim : Primitive (grid ((e:ℤ)^2) a b)) :
    denominatorOverlap (offsetDens e a b) ∣ e^2 := by
  let D := offsetDens e a b
  have E : e^2=cornerLCM D := center_sq_eq_lcm_den he prim
  rw [E]
  exact ((Nat.gcd_dvd_left ..).trans ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))).trans
    (Nat.dvd_lcm_left ..)

include he prim sq norm bound fit in
/-- Each fitted matrix is binary precisely when the observed gcd is one. -/
theorem binary_iff_denominator_overlap_one :
    BinaryDepthPhase.BinaryIndices e idx ↔ denominatorOverlap (offsetDens e a b)=1 := by
  let C := denominatorOverlap (offsetDens e a b)
  let D := offsetDens e a b
  have pos (j) : 0<D j := Rat.den_pos _
  have gpos : 0<fourGCD D := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos 0))
  have cp : 0<C := Nat.gcd_pos_of_pos_left _ gpos
  constructor
  · intro binary
    by_contra bad
    let p := C.minFac
    have hp : p.Prime := Nat.minFac_prime bad
    have dvd : p∣C := Nat.minFac_dvd C
    have pe := hp.dvd_of_dvd_pow (dvd.trans (overlap_dvd_center_sq he prim))
    let i : e.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pe,he.ne'⟩⟩
    have Z := (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mp (binary i)
    exact (hp.factorization_pos_of_dvd cp.ne' dvd).ne' Z
  · intro eq i
    apply (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mpr
    simp [eq]

include he prim sq norm bound fit in
/-- Through depth three the gcd records each nonbinary prime exactly twice. -/
theorem overlap_exponent_of_depth_le_three (i : e.primeFactors) (cap : e.factorization i≤3) :
    (denominatorOverlap (offsetDens e a b)).factorization i =
      if ∀ l, idx i l=0 ∨ idx i l=e.factorization i ∨ idx i l=2*e.factorization i then 0 else 2 := by
  split_ifs with binary
  · exact (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mp binary
  · have nz := mt (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mpr binary
    obtain ⟨j,H,_⟩ := physical_overlap_at_prime he prim sq π idx norm bound fit i
    rw [H] at nz ⊢
    omega


/-- In particular, at a primitive center p³qr the overlap of the actual
four reduced denominators equals p². No factorization of the words is input. -/
theorem one_repeated_prime_overlap (he : 0<e) (prim : Primitive (grid ((e:ℤ)^2) a b))
    (inj : (grid ((e:ℤ)^2) a b).Injective2) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (small : e.primeFactors.card≤3) {p : ℕ} (prime : p.Prime) (cap : e.factorization p≤3)
    (simple : ∀ q∈e.primeFactors, q≠p → e.factorization q≤1) :
    denominatorOverlap (offsetDens e a b)=p^2 := by
  let C := denominatorOverlap (offsetDens e a b)
  let D := offsetDens e a b
  have pos (j) : 0<D j := Rat.den_pos _
  have gpos : 0<fourGCD D := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (pos 0))
  have cp : 0<C := Nat.gcd_pos_of_pos_left _ gpos
  have cd : C∣e^2 := overlap_dvd_center_sq he prim
  obtain ⟨π,idx,norm,bound,fit⟩ := physical_words he prim sq
  have z (q : ℕ) (ne : q≠p) : C.factorization q=0 := by
    by_cases mem : q∈e.primeFactors
    · let i : e.primeFactors := ⟨q,mem⟩
      apply (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mp
      intro l
      have h := simple q mem ne
      have n := bound i l
      change e.factorization (i:ℕ)≤1 at h
      omega
    · by_cases pr : q.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        exact fun dvd => mem (Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow (dvd.trans cd),he.ne'⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ pr
  have nonbinary : ¬ BinaryDepthPhase.BinaryIndices e idx := by
    intro binary
    have r := rank_four_of_binary_indices he prim inj sq π idx norm bound fit binary
    have caprows := (valuationMatrix e idx).rank_le_card_height
    rw [Fintype.card_coe,r] at caprows
    omega
  obtain ⟨i,fail⟩ := not_forall.mp nonbinary
  have i_ne_zero := mt (binary_row_iff_overlap_zero he prim sq π idx norm bound fit i).mpr fail
  have ep : (i:ℕ)=p := by
    by_contra ne
    exact i_ne_zero (z i ne)
  have limit : e.factorization i≤3 := ep ▸ cap
  have val := overlap_exponent_of_depth_le_three he prim sq π idx norm bound fit i limit
  rw [if_neg fail] at val
  apply Nat.factorization_inj cp.ne' (pow_ne_zero _ prime.ne_zero)
  ext q
  by_cases eq : q=p
  · subst q
    rw [Nat.factorization_pow_self prime,←ep]
    exact val
  · rw [z q eq,Nat.factorization_pow,prime.factorization]
    simp [eq]

#print axioms one_repeated_prime_overlap
#print axioms binary_row_iff_overlap_zero
#print axioms overlap_dvd_center_sq
#print axioms binary_iff_denominator_overlap_one
#print axioms overlap_exponent_of_depth_le_three
end MagicSquareCenter.PhaseRelations
