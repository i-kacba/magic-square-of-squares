import MagicSquareResearch.DoubleDepthSharedDirection

/-! Unsigned denominator valuations forced by a signed 1,1,1,2 relation. -/
namespace MagicSquareCenter.TripleLightDenominators

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations AllDepthTripleLight

/-- At each prime of the primitive root, one denominator is exceptional.
At a half-weight row its exponent is k in the doubled direction. At a
zero-weight row its exponent is zero in a light direction. -/
theorem physical_denominator_rows {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2) (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    ∃ (tag : e.primeFactors → Fin 4) (half : e.primeFactors → Bool),
      (∀ i, tag i≠h) ∧ (∃ i l, half i=true ∧ half l=true ∧ tag i≠tag l) ∧
      (∀ i, half i=true → 2∣e.factorization i) ∧
      ∀ (i : e.primeFactors) (j : Fin 4), (offsetDens e a b j).factorization i =
        if j=(if half i then h else tag i) then (if half i then e.factorization i else 0)
          else 2*e.factorization i := by
  obtain ⟨π,idx,unit,N,B,U,F,sub,_⟩ := physical_word_phase_relations he prim inj sq w wn fit
  have cols (j) : |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fit]
  obtain ⟨tag,half,orient,light,rows,depths⟩ := physical_rows he prim sq π idx N B cols h sg (sub rel)
  refine ⟨tag,half,light,two_half_tags he prim inj sq π idx N B cols h sg tag half orient rows,?_,?_⟩
  · intro i hi
    obtain ⟨k,_,H,_⟩ := depths i hi
    exact ⟨k,H⟩
  have weights := OffsetDenominator.physical_weight_recovery he prim sq π idx N B cols
  intro i j
  have Uj := congrArg (fun M : Matrix e.primeFactors (Fin 4) ℚ => M i j) weights
  change |weight (e.factorization i) (idx i j)| =
    ((offsetDens e a b j).factorization i:ℚ)/(2*(e.factorization i:ℚ)) at Uj
  have ab (r s : Bool) (x : ℚ) : |(signInt r:ℚ)*(signInt s:ℚ)*x|=|x| := by
    cases r <;> cases s <;> simp [signInt]
  have V := congrArg abs (rows i j)
  rw [ab,Uj] at V
  have kpos : (0:ℚ)<(e.factorization i:ℚ) := by exact_mod_cast BinaryDepthPhase.depth_pos he i
  have Eq := (div_eq_iff (show 2*(e.factorization i:ℚ)≠0 by positivity)).mp V
  cases hh : half i <;> by_cases J : j=h <;> by_cases T : j=tag i
  all_goals first | exact ((light i) (T.symm.trans J)).elim |
    (apply (Nat.cast_inj (R:=ℚ)).mp; simp [hh,J,T,pattern,light i,Ne.symm (light i)] at Eq ⊢; linarith only [Eq])

/-- The factorization outside the primitive center is zero in every physical denominator. -/
theorem denominator_supported {e : ℕ} {a b : ℤ} (he : 0<e) (j : Fin 4) (p : ℕ)
    (no : p∉e.primeFactors) : (offsetDens e a b j).factorization p=0 := by
  have sub : offsetDens e a b j ∣ e^2 := by
    change (normalizedCorner e (directions a b j)).den ∣ _
    rw [corner_den he]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have le := (Nat.factorization_le_iff_dvd (Rat.den_pos _).ne' (pow_ne_zero 2 he.ne')).mpr sub p
  have v : e.factorization p=0 := by
    by_contra v
    exact no (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using v)
  simp [Nat.factorization_pow,Finsupp.smul_apply,v] at le
  exact le

#print axioms physical_denominator_rows
#print axioms denominator_supported
end MagicSquareCenter.TripleLightDenominators
