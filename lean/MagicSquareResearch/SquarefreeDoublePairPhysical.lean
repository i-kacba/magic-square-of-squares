import MagicSquareResearch.SquarefreeDoublePairLayouts
import MagicSquareResearch.SquarefreeResidualProfiles

/-! The 1:1:2:2 projection tests for the actual squarefree Gaussian words. -/
namespace MagicSquareCenter.SquarefreeDoublePair
open ThreePrimeResidual ThreePrimeResidual.Physical GlobalQuartet
open PhaseRelations
open MagicSquareCenter.GaussianWords (weight valuationMatrix physical_squarefree_residual_profiles)
open SquarefreeDenseBlocks (polarity)
open SquarefreeResidualProfiles (entries signed)

def exponent (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) : ℤ :=
  signInt (sg j)*((if (σ j).val<2 then (1:ℕ) else 2):ℤ)

theorem cast_exponent (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    (fun j => (exponent σ sg j:ℚ))=coefficient σ sg := by
  funext j
  unfold exponent coefficient profile
  push_cast
  cases sg j <;> by_cases J : (σ j).val<2 <;> simp [J,polarity,signInt]

private def offsetRat (e : ℕ) (a b : ℤ) (j : Fin 4) : ℚ := (directions a b j:ℚ)/(e:ℚ)^2

/-- The signed kernel relation gives a pair-data certificate from the
actual four squared Gaussian words, with either ordering in each pair. -/
theorem physical_pair_data {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    (∀ j, offsetRat e a b j≠0) ∧ Nonempty
      (PairData (offsetRat e a b (σ.symm 2)) (offsetRat e a b (σ.symm 3))
        (offsetRat e a b (σ.symm 0)) (offsetRat e a b (σ.symm 1))) := by
  classical
  let w := columnWords π (fun i => e.factorization i) idx
  have pn (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    (pn i).1.factorization_pos_of_dvd he.ne' (pn i).2.1
  have nn (i : e.primeFactors) : π i≠0 := (gaussian_prime_of_norm (pn i).1 (norm i)).ne_zero
  have Wn (j : Fin 4) : (w j).norm.natAbs=e^2 := columnWords_norm he π idx norm bound j
  have W0 (j : Fin 4) : w j≠0 := by
    intro N
    exact (pow_ne_zero 2 he.ne') (by simpa [N] using (Wn j).symm)
  let z (j : Fin 4) : ℂˣ := Units.mk0 _ (gaussPhase_ne_zero (W0 j))
  have p (j : Fin 4) : Projects (z j) (offsetRat e a b j) := by
    have O : (w j*w j).im=offset (w j) := by simp [offset,pow_two]
    have B : Projects (z j) ((offset (w j):ℚ)/(e:ℚ)^2) := integer_phase_projects he (Wn j) O
    unfold offsetRat
    have M : |offset (w j)|=|directions a b j| := fit j
    rcases abs_eq_abs.mp M with H|H
    · rwa [H] at B
    · have C := projects_neg_coordinate B
      simpa only [H,Int.cast_neg,neg_div,neg_neg] using C
  have fits : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  obtain ⟨nz,uniq⟩ := MagicNumbers.magnitudes_of_fits distinct fits
  have en : (e:ℚ)^2≠0 := by positivity
  have off0 (j : Fin 4) : offsetRat e a b j≠0 := by
    have D : directions a b j≠0 := by
      intro E
      exact nz j (abs_eq_zero.mp (by rw [fit,E,abs_zero]))
    exact div_ne_zero (by exact_mod_cast D) en
  have sep {j k : Fin 4} (N : j≠k) : |offsetRat e a b j|≠|offsetRat e a b k| := by
    intro E
    apply N
    apply uniq
    change |offset (columnWords π (fun i => e.factorization i) idx j)|=
      |offset (columnWords π (fun i => e.factorization i) idx k)|
    rw [fit,fit]
    simp only [offsetRat,abs_div,←Int.cast_abs,div_left_inj' (abs_ne_zero.mpr en)] at E
    exact_mod_cast E
  have KC : (fun j => (exponent σ sg j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin :=
    cast_exponent σ sg ▸ K
  have C := character_one_of_mem_ker π nn (fun i => e.factorization i) pos idx bound (exponent σ sg) KC
  have U : (∏ j, z j^exponent σ sg j)=1 := by
    apply Units.ext
    simpa [z,Units.coe_prod] using C
  let f (j : Fin 4) := z (σ.symm j)^signInt (sg (σ.symm j))
  have proj (j : Fin 4) : Projects (f j) (offsetRat e a b (σ.symm j)) := by
    by_cases h : sg (σ.symm j)
    · simpa [f,signInt,h] using p (σ.symm j)
    · simpa [f,signInt,h] using inverse_projects (p (σ.symm j))
  have J (j : Fin 4) : z (σ.symm j)^exponent σ sg (σ.symm j)=
      f j ^ (if j.val<2 then (1:ℕ) else 2) := by
    unfold exponent f
    rw [σ.apply_symm_apply,zpow_mul]
    by_cases H : j.val<2 <;> simp [H]
  have V : (∏ j, z (σ.symm j)^exponent σ sg (σ.symm j))=1 :=
    (Equiv.prod_comp σ.symm (fun j => z j^exponent σ sg j)).trans U
  simp only [J,Fin.prod_univ_four] at V
  change f 0^1*f 1^1*f 2^2*f 3^2=1 at V
  have E : (f 0*f 1)*(f 2*f 3)^2=1 := by
    rw [mul_pow,←mul_assoc]
    simpa only [pow_one] using V
  exact ⟨off0,projected_pairs (proj 2) (proj 3) (proj 0) (proj 1)
    (sep (σ.symm.injective.ne (by decide))) (sep (σ.symm.injective.ne (by decide))) E⟩

/-- The geometric obstruction for each actual assignment of the four weights. -/
theorem physical_layout_test {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    (K : coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    LayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) (σ.symm 2) (σ.symm 3) := by
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have Q (j : Fin 4) : offsetRat e a b j=coordinates x y j := by
    fin_cases j <;> simp [offsetRat,coordinates,x,y,directions,add_div,sub_div]
  obtain ⟨NZ,⟨P⟩⟩ := physical_pair_data he distinct π idx norm bound fit σ sg K
  rw [Q,Q,Q,Q] at P
  exact layout_of_pairs (fun j => Q j ▸ NZ j) σ P

/-- The remaining rank-three squarefree normal uses all four row types and
satisfies the geometric condition for its actual doubled positions. -/
theorem residual_profile_test {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ ∃ σ sg,
      coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ t : Fin 4, ∃ i : e.primeFactors,
        (fun j => weight (e.factorization i) (idx i j))=rowVector σ sg t ∨
        (fun j => weight (e.factorization i) (idx i j))= -(rowVector σ sg t)) ∧
      LayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) (σ.symm 2) (σ.symm 3) := by
  obtain ⟨eq,c,ne,K,_,P,_⟩ :=
    physical_squarefree_residual_profiles he sf prim distinct sq π idx norm bound fit rank
  obtain ⟨g,σ,sg,gp,E⟩ := (SquarefreeResidualProfiles.profile_1122_iff ne).mp P
  have cast (j : Fin 4) : (signed (1,1,2,2) σ sg j:ℚ)=coefficient σ sg j := by
    have coeff (k : Fin 4) : (entries (1,1,2,2) k:ℚ)=profile k := by fin_cases k <;> decide
    unfold signed coefficient
    push_cast
    rw [coeff]
    cases sg j <;> simp [signInt,polarity]
  have scale : (fun j => (c j:ℚ))=(g:ℚ) • coefficient σ sg := by
    funext j
    have H := congrArg (fun t : ℤ => (t:ℚ)) (E j)
    push_cast at H
    rw [cast] at H
    simpa [Pi.smul_apply,smul_eq_mul] using H
  have gn : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
  rw [scale] at K
  have C := ((LinearMap.ker (valuationMatrix e idx).mulVecLin).smul_mem_iff gn).mp K
  exact ⟨eq,σ,sg,C,four_rows_required he sf prim distinct sq π idx norm bound fit σ sg eq.ge C,
    physical_layout_test he distinct π idx norm bound fit σ sg C⟩

#print axioms physical_pair_data
#print axioms physical_layout_test
#print axioms residual_profile_test
end MagicSquareCenter.SquarefreeDoublePair
