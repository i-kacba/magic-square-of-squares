import MagicSquareResearch.CenterOffsetDenominatorLocal
import MagicSquareResearch.CenterValuationRows
import MagicSquareResearch.DenominatorHeight

/-! Prime-by-prime recovery of the absolute physical exponent matrix. -/
namespace MagicSquareCenter.OffsetDenominator

open ThreePrimeResidual PhaseRelations GaussianWords

private theorem valuations_of_content {e p t : ℕ} {d : ℤ} (he : 0<e) (hp : p.Prime)
    (bound : t≤2*e.factorization p)
    (content : ∃ n : ℕ, d.natAbs=p^(2*min t (2*e.factorization p-t))*n ∧ (t≠e.factorization p → ¬p ∣ n)) :
    let k := e.factorization p
    (normalizedCorner e d).den.factorization p=2*((t:ℤ)-k).natAbs ∧
    (t≠k → d.natAbs.factorization p=2*min t (2*k-t)) ∧
    (t=k → (p:ℤ)^(2*k) ∣ d) := by
  let k := e.factorization p
  let m := min t (2*k-t)
  obtain ⟨n,C,U⟩ := content
  change d.natAbs=p^(2*m)*n at C
  have E : (e^2).factorization p=2*k := by simp [Nat.factorization_pow,k]
  have es : e^2≠0 := pow_ne_zero _ he.ne'
  have low : p^(2*m) ∣ d.natAbs := ⟨n,C⟩
  have unbal (ne : t≠k) : d.natAbs≠0 ∧ d.natAbs.factorization p=2*m := by
    have unit := U ne
    have nz : n≠0 := fun h => unit (h ▸ dvd_zero _)
    have pn := pow_ne_zero (2*m) hp.ne_zero
    rw [C,Nat.factorization_mul pn nz,Finsupp.add_apply,Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd unit,add_zero]
    exact ⟨mul_ne_zero pn nz,rfl⟩
  have bal (eq : t=k) : p^(2*k) ∣ d.natAbs := by
    have mk : m=k := by dsimp [m]; omega
    rwa [mk] at low
  refine ⟨?_,fun ne => (unbal ne).2,fun eq => ?_⟩
  · rw [corner_den he,Nat.factorization_div (Nat.gcd_dvd_left ..),Finsupp.tsub_apply,E]
    by_cases eq : t=k
    · have h := Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization es).mpr E.ge) (bal eq)
      have gz : (e^2).gcd d.natAbs≠0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero es)).ne'
      have cap := (hp.pow_dvd_iff_le_factorization gz).mp h
      rw [Nat.sub_eq_zero_of_le cap]
      simp [eq,k]
    · obtain ⟨dn,D⟩ := unbal eq
      rw [Nat.factorization_gcd es dn]
      change 2*k-min ((e^2).factorization p) (d.natAbs.factorization p) = 2*((t:ℤ)-k).natAbs
      rw [E,D]
      change t≤2*k at bound
      dsimp [m]
      omega
  · exact_mod_cast Int.natCast_dvd.mpr (bal eq)

/-- Every absolutely fitted Gaussian factorization yields the same denominator
law on every physical direction, including zero and all balanced allocations. -/
theorem physical_offset_valuations {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (i : e.primeFactors) (j : Fin 4) :
    let k := e.factorization i
    let t := idx i j
    let d := directions a b j
    (normalizedCorner e d).den.factorization i=2*((t:ℤ)-k).natAbs ∧
    (t≠k → d.natAbs.factorization i=2*min t (2*k-t)) ∧ (t=k → ((i:ℕ):ℤ)^(2*k) ∣ d) := by
  have prime (l : e.primeFactors) := (Nat.mem_primeFactors.mp l.property).1
  have odd (l : e.primeFactors) : (l:ℕ)%2=1 := by
    have := primitive_center_prime_mod_four (prime l) (Nat.mem_primeFactors.mp l.property).2.1 prim sq
    omega
  obtain ⟨L,R⟩ := word_multiplicities Subtype.val (fun l => e.factorization l) π prime odd
    Subtype.val_injective norm idx bound i j
  have nz := columnWords_ne_zero Subtype.val (fun l => e.factorization l) π prime norm idx j
  exact valuations_of_content he (prime i) (bound i j)
    (offset_content (prime i) (odd i) (norm i) nz (bound i j) L R (fit j))

/-- Matrix computed from the four reduced rational offsets and rational prime depths. -/
noncomputable def denominatorWeights (e : ℕ) (q : Fin 4 → ℚ) : Matrix e.primeFactors (Fin 4) ℚ :=
  Matrix.of fun i j => ((q j).den.factorization i:ℚ)/(2*(e.factorization i:ℚ))

/-- The factorization of the center and the four rational offsets suffice to
compute each entry of the absolute weight matrix without choosing Gaussian factors. -/
theorem physical_weight_recovery {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|) :
    Matrix.of (fun (i : e.primeFactors) j => |weight (e.factorization i) (idx i j)|) =
      denominatorWeights e (fun j => normalizedCorner e (directions a b j)) := by
  ext i j
  change |weight (e.factorization i) (idx i j)| =
    ((normalizedCorner e (directions a b j)).den.factorization i:ℚ)/(2*(e.factorization i:ℚ))
  have D := (physical_offset_valuations he prim sq π idx norm bound fit i j).1
  rw [D,weight,abs_div,abs_of_nonneg (show (0:ℚ)≤(e.factorization i:ℚ) by positivity),Nat.cast_mul,Nat.cast_ofNat]
  have eq : ((((idx i j:ℤ)-(e.factorization i:ℤ)).natAbs:ℕ):ℚ)=|(idx i j:ℚ)-(e.factorization i:ℚ)| := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [eq,mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)]

#print axioms physical_offset_valuations
#print axioms physical_weight_recovery
end MagicSquareCenter.OffsetDenominator
