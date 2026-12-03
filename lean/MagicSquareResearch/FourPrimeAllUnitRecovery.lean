import MagicSquareResearch.FourPrimeAllUnitOrbit

/-! Reconstruction on the norm-one torus. Indices j run over cells, i over
prime factors. One switching witness is used throughout the product. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open GlobalQuartet MagicSquareCenter

def exponentMatrix (U : Signs) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun j i => signInt (U j i)

private def inverse4 (n : Fin 5) : Fin 4 → Fin 4 → ℤ := ![
  ![![2,-2,-2,-2],![-2,0,0,2],![-2,0,2,0],![-2,2,0,0]],
  ![![0,0,-2,-2],![0,-2,0,2],![-2,0,2,0],![-2,2,0,0]],
  ![![0,-2,0,-2],![-2,0,0,2],![0,2,-2,0],![-2,0,2,0]],
  ![![-2,-2,2,-2],![0,0,-2,2],![0,2,-2,0],![-2,0,2,0]],
  ![![-1,-1,-1,-1],![-1,-1,1,1],![-1,1,-1,1],![-1,1,1,-1]]] n

theorem named_determinants (n : Fin 5) : (exponentMatrix (named n)).det =
    (![8,8,-8,-8,-16] : Fin 5 → ℤ) n := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three]
  fin_cases n <;> decide +kernel

private theorem inv_named : ∀ n i k,
    ∑ j, inverse4 n i j * signInt (named n j k) = if i=k then 4 else 0 := by
  simp only [Fin.sum_univ_four]; decide +kernel

/-- 4 times the inverse has integral entries in every physical orientation. -/
theorem inverse_character {U : Signs} {n} (sw : Switched U n) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℤ, B * exponentMatrix U = 4 • (1 : Matrix _ _ ℤ) := by
  obtain ⟨t,u,r,c,h⟩ := sw
  let ep := Equiv.ofBijective (cells u) (Finite.injective_iff_bijective.mp ((permutations_valid.2 u).1))
  let C (i j : Fin 4) := inverse4 n (primes t i) (cells u j)
  have cert (i k) : ∑ j, C i j * signInt (relabel n t u j k) = if i=k then 4 else 0 := by
    change (∑ j, (fun l => inverse4 n (primes t i) l * signInt (named n l (primes t k))) (ep j))=_
    rw [Equiv.sum_comp ep (fun l => inverse4 n (primes t i) l * signInt (named n l (primes t k))),inv_named]
    simp [(permutations_valid.1 t).eq_iff]
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => signInt (r i)*signInt (c j)*C i j
  refine ⟨B,?_⟩
  ext i k
  have v j : B i j * exponentMatrix U j k =
      (signInt (r i)*signInt (r k))*(C i j*signInt (relabel n t u j k)) := by
    change signInt (r i)*signInt (c j)*C i j*signInt (U j k)=_
    rw [h]
    have sg : ∀ a b c, signInt (a ^^ (b ^^ c))=signInt a*signInt b*signInt c := by decide
    have cc : signInt (c j)^2=1 := (by decide : ∀ b : Bool, signInt b^2=1) _
    rw [sg]
    linear_combination (signInt (r i)*signInt (r k)*C i j*signInt (relabel n t u j k))*cc
  rw [Matrix.mul_apply,Finset.sum_congr rfl (fun j _ => v j),←Finset.mul_sum,cert]
  by_cases eq : i=k
  · subst k
    cases r i <;> simp [Matrix.smul_apply,signInt]
  · simp [eq,Matrix.smul_apply]

def monomials {K : Type*} [CommGroup K] (A : Matrix (Fin 4) (Fin 4) ℤ) (g : Fin 4 → K) (j : Fin 4) : K :=
  ∏ i, g i ^ A j i

theorem compose_monomials {K : Type*} [CommGroup K] (B A : Matrix (Fin 4) (Fin 4) ℤ) (g : Fin 4 → K) :
    monomials B (monomials A g) = monomials (B*A) g := by
  funext i
  simp only [monomials,←Finset.prod_zpow,←zpow_mul,Matrix.mul_apply]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Fin.prod_univ_four,Fin.sum_univ_four,←zpow_add]
  congr 1
  ring

private theorem diagonal_monomials {K : Type*} [CommGroup K] (m : ℤ) (g : Fin 4 → K) (i : Fin 4) :
    monomials (m • (1 : Matrix (Fin 4) (Fin 4) ℤ)) g i = g i ^ m := by
  simp [monomials,Matrix.smul_apply,Matrix.one_apply]

theorem adjugate_recovery {K : Type*} [CommGroup K] (U : Signs) (g : Fin 4 → K) (i : Fin 4) :
    monomials (exponentMatrix U).adjugate (monomials (exponentMatrix U) g) i =
    g i ^ (exponentMatrix U).det := by
  rw [compose_monomials,Matrix.adjugate_mul,diagonal_monomials]

private noncomputable def blockPhase {e p a} (H : Support e p) (A : Factors p a) (i : Fin 4) : ℂˣ :=
  Units.mk0 (gaussPhase (a i)^2) (pow_ne_zero _ (gaussPhase_ne_zero (by
    intro eq
    have N := A.norm i
    rw [eq] at N
    exact (H.prime i).ne_zero (by exact_mod_cast (show (0:ℤ)=p i from N).symm))))

/-- Actual normalized word squares, with a single generator per prime.
The witness B reconstructs the fourth power in all four rows simultaneously. -/
theorem physical_recovery {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    ∃ (B : Matrix (Fin 4) (Fin 4) ℤ) (z : Fin 4 → ℂˣ),
      (∀ j, (z j:ℂ)=gaussPhase (word a (M j))) ∧
      ∀ i, ((monomials (K:=ℂˣ) B z i : ℂˣ):ℂ)=(gaussPhase (a i)^2)^4 := by
  obtain ⟨n,sw,_⟩ := physical_catalogue H A S distinct pure
  obtain ⟨B,cert⟩ := inverse_character sw
  let g := blockPhase H A
  let z := monomials (exponentMatrix (signs M)) g
  refine ⟨B,z,?_,?_⟩
  · intro j
    rw [word,gaussPhase_prod]
    change ((∏ i, g i ^ signInt (decide (M j i=2)) : ℂˣ):ℂ)=_
    rw [Units.coe_prod]
    apply Finset.prod_congr rfl
    intro i _
    have choices := (by decide : ∀ d : Digit, d≠1 → d=0 ∨ d=2) _ (pure j i)
    rcases choices with h|h <;> simp [h,part,signInt,g,blockPhase,gaussPhase_pow,gaussPhase_star,inv_pow]
  · intro i
    simp only [z,compose_monomials,cert,show (4 • (1 : Matrix (Fin 4) (Fin 4) ℤ))=(4:ℤ) • 1 by rfl,
      diagonal_monomials]
    rfl

theorem rank_iff_unique_class (U : Signs) :
    LinearIndependent (ZMod 3) (smat U).row ↔ ∃! n, Switched U n := by
  refine ⟨catalogue,?_⟩
  rintro ⟨n,sw,_⟩
  obtain ⟨B,h⟩ := inverse_character sw
  let cast : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod 3) :=
    (Int.castRingHom (ZMod 3)).mapMatrix
  have E := congrArg cast h
  rw [map_mul] at E
  have one : cast (4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) = 1 := by
    ext i j
    change (((4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j : ℤ):ZMod 3) = _
    by_cases h : i=j
    · subst j; simp [Matrix.smul_apply]; decide
    · simp [Matrix.smul_apply,h]
  rw [one] at E
  change cast B * smat U=1 at E
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A:=smat U)
  intro z
  have N := congrArg Matrix.det E
  rw [Matrix.det_mul,z,mul_zero,Matrix.det_one] at N
  exact zero_ne_one N

/-- The torus alone allows the same noncolliding layout in every orbit,
even with a fourth root for each individual factor. -/
theorem real_torus_control (n : Fin 5) : ∃ a : Fin 4 → Circle, ∀ j,
    ((monomials (K:=Circle) (exponentMatrix (named n)) (fun i => a i^4) j : Circle):ℂ).im =
    (![1/10,3/10,4/10,-2/10] : Fin 4 → ℝ) j := by
  let d : Fin 4 → ℝ := ![1/10,3/10,4/10,-2/10]
  let root (j : Fin 4) := Circle.exp (Real.arcsin (d j)/4)
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (inverse4 n)
  let g := monomials B root
  let a i := Circle.exp (Complex.arg (g i:ℂ)/4)
  have fourth (v : ℝ) : Circle.exp (v/4)^4=Circle.exp v := by
    rw [←Circle.exp_natCast_mul]; congr 1; push_cast; ring
  have pre (i) : a i^4=g i := (fourth _).trans (Circle.exp_arg _)
  have right : exponentMatrix (named n)*B=(4:ℤ) • (1 : Matrix _ _ ℤ) := by
    ext j k
    exact (by simp only [Fin.sum_univ_four]; decide +kernel :
      ∀ n j k, ∑ i, signInt (named n j i)*inverse4 n i k =
        ((4:ℤ) • (1:Matrix (Fin 4) (Fin 4) ℤ)) j k) _ _ _
  refine ⟨a,?_⟩
  intro j
  simp only [pre,g,compose_monomials,right,diagonal_monomials]
  change ((root j ^ (4:ℕ) : Circle):ℂ).im=d j
  rw [show root j^4=Circle.exp (Real.arcsin (d j)) from fourth _,Circle.coe_exp]
  have range : -1≤d j ∧ d j≤1 := by fin_cases j <;> norm_num [d]
  simpa only [Complex.exp_ofReal_mul_I_im] using Real.sin_arcsin range.1 range.2

#print axioms named_determinants
#print axioms rank_iff_unique_class
#print axioms real_torus_control
#print axioms inverse_character
#print axioms adjugate_recovery
#print axioms physical_recovery
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
