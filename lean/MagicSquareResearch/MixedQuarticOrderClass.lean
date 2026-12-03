import MagicSquareResearch.MixedQuarticOrderMaximal
import MagicSquareResearch.MixedQuarticOrderArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Ideal.Int

/-! A finite Minkowski certificate for the quartic class number. -/
namespace MixedQuarticOrder

open Matrix Module NumberField Ideal
open scoped NumberField BigOperators

noncomputable section

def scalePolys {R : Type*} [CommRing R] (x : R) : Fin 4 → R :=
  ![64,18+270*x-34*x^2+2*x^3,-153-659*x+81*x^2-5*x^3,231+357*x-47*x^2+3*x^3]

theorem scale_generator (i : Fin 4) :
    (64:O)*integralGenerator i=scalePolys thetaInt i := by
  apply NumberField.RingOfIntegers.coe_injective
  fin_cases i <;>
    simp [scalePolys,candidateBasis_apply,generator,rationalColumns,coords,Algebra.smul_def,
      map_ofNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem map_scalePolys {R : Type*} [CommRing R] (f : O →+* R) (i : Fin 4) :
    f (scalePolys thetaInt i)=scalePolys (f thetaInt) i := by
  fin_cases i <;> simp [scalePolys,Matrix.cons_val_two,Matrix.cons_val_three,map_ofNat]

def residueEval {R : Type*} [CommRing R] (v : Fin 4 → ℤ) (x : R) : R :=
  ∑ i, (v i:R)*scalePolys x i

theorem scaled_residue {R : Type*} [CommRing R] (f : O →+* R) (v : Fin 4 → ℤ) :
    (64:R)*f (expand v)=residueEval v (f thetaInt) := by
  simp only [expand,residueEval,map_sum,Finset.mul_sum,zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have E := congrArg f (scale_generator i)
  rw [map_mul,map_ofNat,map_scalePolys] at E
  rw [map_mul,map_intCast,mul_left_comm,E]

theorem thetaInt_relation : quartic thetaInt=0 := by
  apply NumberField.RingOfIntegers.coe_injective
  simpa [quartic,map_ofNat] using theta_relation

def smallPrime : Fin 5 → ℕ := ![7,11,13,17,19]

private def smallVector : Fin 5 → Fin 4 → ℤ :=
  ![![-3,0,0,-1], ![2,0,1,0], ![4,0,-1,2], ![-1,2,-2,-1], ![1,0,0,1]]

private theorem smallPrime_prime (i : Fin 5) : (smallPrime i).Prime := by
  fin_cases i <;> decide

private theorem smallPrime_large (i : Fin 5) : 5 ≤ smallPrime i := by
  fin_cases i <;> decide

private theorem smallPrime_bound (i : Fin 5) : (64:ZMod (smallPrime i)) ≠ 0 := by
  fin_cases i <;> decide

private theorem smallVector_norm (i : Fin 5) :
    (Algebra.norm ℤ (expand (smallVector i))).natAbs=smallPrime i := by
  rw [norm_expand]
  fin_cases i <;> decide

private theorem smallVector_residue (i : Fin 5) :
    ∀ q : ZMod (smallPrime i), quartic q=0 → residueEval (smallVector i) q=0 := by
  fin_cases i
  · change ∀ q : ZMod 7, quartic q=0 → residueEval (smallVector 0) q=0
    decide
  · change ∀ q : ZMod 11, quartic q=0 → residueEval (smallVector 1) q=0
    decide
  · change ∀ q : ZMod 13, quartic q=0 → residueEval (smallVector 2) q=0
    decide
  · change ∀ q : ZMod 17, quartic q=0 → residueEval (smallVector 3) q=0
    decide
  · change ∀ q : ZMod 19, quartic q=0 → residueEval (smallVector 4) q=0
    decide

private theorem no_root_five : ∀ q : ZMod 5, quartic q≠0 := by decide

private theorem classify_small_prime {p : ℕ} (hp : p.Prime) (ub : p<22) :
    p=2 ∨ p=3 ∨ p=5 ∨ ∃ i : Fin 5, p=smallPrime i := by
  have P := hp.two_le
  interval_cases p <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨1,rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨2,rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨3,rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨4,rfl⟩))
    | exact False.elim ((by decide : ¬ Nat.Prime _) hp)

private abbrev minkowski : ℝ :=
  (4/Real.pi)^InfinitePlace.nrComplexPlaces K *
    ((Nat.factorial (Module.finrank ℚ K):ℝ)/(Module.finrank ℚ K:ℝ)^(Module.finrank ℚ K) *
      Real.sqrt (|(NumberField.discr K:ℤ)|:ℝ))

theorem minkowski_lt_22 : minkowski<22 := by
  rw [show minkowski=(4/Real.pi)^InfinitePlace.nrComplexPlaces K *
    ((Nat.factorial (Module.finrank ℚ K):ℝ)/(Module.finrank ℚ K:ℝ)^(Module.finrank ℚ K) *
      Real.sqrt (|(NumberField.discr K:ℤ)|:ℝ)) from rfl,complex_places,degree,field_discriminant]
  norm_num
  have S : Real.sqrt 31968 ≤ 179 := (Real.sqrt_le_iff).mpr (by norm_num)
  have pi : (31/10:ℝ)<Real.pi := by linarith [Real.pi_gt_d2]
  have E : (4/Real.pi)*(3/32*Real.sqrt 31968) = (3/8*Real.sqrt 31968)/Real.pi := by ring
  rw [E]
  exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith)

private theorem map_quartic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : f (quartic x)=quartic (f x) := by
  simp [quartic,map_ofNat]

private def residue_of_prime_norm {p : ℕ} (hp : p.Prime) {P : Ideal O}
    (N : Ideal.absNorm P=p) : (O ⧸ P) ≃+* ZMod p := by
  letI : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by rw [N]; exact hp.ne_zero)
  letI : Fintype (O ⧸ P) := Fintype.ofFinite _
  have card : Fintype.card (O ⧸ P)=p := by
    rw [← Nat.card_eq_fintype_card]
    simpa [Ideal.absNorm_apply,Submodule.cardQuot_apply] using N
  exact (ZMod.ringEquivOfPrime (O ⧸ P) hp card).symm

/-- Reduction at the principal degree-one prime in the Minkowski table. -/
def smallReduction (i : Fin 5) : O →+* ZMod (smallPrime i) :=
  let P := Ideal.span {expand (smallVector i)}
  have N : Ideal.absNorm P=smallPrime i := by
    rw [show P=Ideal.span {expand (smallVector i)} from rfl,Ideal.absNorm_span_singleton]
    exact smallVector_norm i
  (residue_of_prime_norm (smallPrime_prime i) N).toRingHom.comp (Ideal.Quotient.mk P)

private theorem residue_degree_one {p : ℕ} (hp : p.Prime) {P : Ideal O}
    [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (large : 5≤p) (bound : p^P.inertiaDeg ℤ < 22) : Ideal.absNorm P=p := by
  have pos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  have one : P.inertiaDeg ℤ=1 := by
    by_contra Z
    have H : p^2≤p^P.inertiaDeg ℤ := pow_le_pow_right' hp.one_le (by omega)
    have G : 25≤p^2 := by simpa using pow_le_pow_left' large 2
    omega
  simpa [one] using (Ideal.pow_inertiaDeg p P).symm

theorem root_of_reduction {p : ℕ} (f : O →+* ZMod p) :
    quartic (f thetaInt)=0 := by
  rw [←map_quartic,thetaInt_relation,map_zero]

theorem pid : IsPrincipalIdealRing O := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hmem hp P HP NP
  letI : P.IsPrime := HP.1
  letI : P.LiesOver (Ideal.span {(p:ℤ)}) := HP.2
  have p_mem : (p:O)∈P := by
    change (p:ℤ)∈P.under ℤ
    rw [←Ideal.over_def (P:=P) (p:=Ideal.span {(p:ℤ)})]
    exact Ideal.subset_span (by simp)
  have hP0 : P≠⊥ := by
    intro E
    rw [E,Ideal.mem_bot] at p_mem
    exact hp.ne_zero (by exact_mod_cast p_mem)
  change p^P.inertiaDeg ℤ ≤ ⌊minkowski⌋₊ at NP
  have f : (⌊minkowski⌋₊:ℝ) ≤ minkowski := Nat.floor_le (by dsimp [minkowski]; positivity)
  have ub : p^P.inertiaDeg ℤ < 22 := by
    exact_mod_cast (show ((p^P.inertiaDeg ℤ:ℕ):ℝ) < 22 from
      (show ((p^P.inertiaDeg ℤ:ℕ):ℝ) ≤ (⌊minkowski⌋₊:ℝ) by exact_mod_cast NP).trans_lt
        (f.trans_lt minkowski_lt_22))
  have pf : p≤p^P.inertiaDeg ℤ := by
    calc
      p = p^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right' hp.one_le (Ideal.inertiaDeg_pos P ℤ)
  have pBound : p<22 := pf.trans_lt ub
  rcases classify_small_prime hp pBound with rfl|rfl|rfl|⟨i,rfl⟩
  · rcases prime_above_two HP.1 p_mem with H|H <;> rw [H] <;> infer_instance
  · rw [prime_above_three HP.1 p_mem]
    infer_instance
  · have N := residue_degree_one hp (by decide : 5≤5) ub
    let f := (residue_of_prime_norm hp N).toRingHom.comp (Ideal.Quotient.mk P)
    exact (no_root_five _ (root_of_reduction f)).elim
  · let _ : Fact (smallPrime i).Prime := ⟨hp⟩
    have N := residue_degree_one hp (smallPrime_large i) ub
    let e := residue_of_prime_norm hp N
    let f := e.toRingHom.comp (Ideal.Quotient.mk P)
    have Z := scaled_residue f (smallVector i)
    rw [smallVector_residue i _ (root_of_reduction f)] at Z
    have mem : expand (smallVector i) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply e.injective
      rw [map_zero]
      exact (mul_eq_zero.mp Z).resolve_left (smallPrime_bound i)
    rw [eq_span_of_mem_prime_norm hp HP.1 mem (smallVector_norm i)]
    infer_instance

theorem class_number_one : NumberField.classNumber K=1 :=
  NumberField.classNumber_eq_one_iff.mpr pid

#print axioms minkowski_lt_22
#print axioms class_number_one
end
end MixedQuarticOrder
