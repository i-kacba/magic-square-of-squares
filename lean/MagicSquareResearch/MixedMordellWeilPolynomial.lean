import MagicSquareResearch.MixedMordellWeil
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Polynomial certificates for the two Kummer height estimates. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry
noncomputable section

abbrev KummerVector := Fin 4 → ℚ
abbrev PairIndex := Fin 4 × Fin 4

def vector (G : AffinePicard) : KummerVector := coordinates (reducedChart G)

theorem height_vector (G : AffinePicard) : kummerHeight G=Height.logHeight (vector G) :=
  Projectivization.logHeight_mk _

private def tensor (v w : KummerVector) (ij : PairIndex) : ℚ := v ij.1*w ij.2

/-- Symmetric tensor coordinates, with each diagonal entry counted once. -/
def symmetric (v w : KummerVector) (ij : PairIndex) : ℚ :=
  if ij.1=ij.2 then v ij.1*w ij.2 else v ij.1*w ij.2+v ij.2*w ij.1

private def symForm (ij : PairIndex) : MvPolynomial PairIndex ℚ :=
  if ij.1=ij.2 then MvPolynomial.X ij else MvPolynomial.X ij+MvPolynomial.X (ij.2,ij.1)

private def recoverForm (ij kl : PairIndex) : MvPolynomial PairIndex ℚ :=
  (if kl=ij then MvPolynomial.X ij else 0)-
    (if ij.1≠ij.2 ∧ kl=(ij.1,ij.1) then MvPolynomial.X (ij.2,ij.2) else 0)

private theorem sym_eval (v w : KummerVector) (ij : PairIndex) :
    (symForm ij).eval (tensor v w)=symmetric v w ij := by
  by_cases h : ij.1=ij.2 <;> simp [symForm,symmetric,tensor,h]

private theorem recover_homogeneous (ij kl : PairIndex) : (recoverForm ij kl).IsHomogeneous 1 := by
  unfold recoverForm
  apply MvPolynomial.IsHomogeneous.sub
  all_goals split_ifs <;> simp [MvPolynomial.isHomogeneous_X,MvPolynomial.isHomogeneous_zero]

private theorem recover_eval (v w : KummerVector) (ij : PairIndex) :
    ∑ kl, (recoverForm ij kl).eval (tensor v w)*(symForm kl).eval (tensor v w)
      = (tensor v w ij)^(1+1 : ℕ) := by
  classical
  have eval_ite (p : Prop) [Decidable p] (f : MvPolynomial PairIndex ℚ) :
      (MvPolynomial.eval (tensor v w)) (if p then f else 0)=
        if p then (MvPolynomial.eval (tensor v w)) f else 0 := by
    by_cases h : p <;> simp [h]
  simp only [recoverForm, map_sub, eval_ite, MvPolynomial.eval_X, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', sym_eval]
  by_cases h : ij.1=ij.2
  · simp [symmetric,tensor,h,pow_two]
  · simp [symmetric, tensor, h, Finset.sum_ite_eq', pow_two]
    ring

/-- Recovering the rank-one tensor from its symmetric entries gives a lower
height bound for those entries in projective dimension three. -/
theorem symmetric_height_lower :
    ∃ C : ℝ, ∀ {v w : KummerVector}, v≠0 → w≠0 →
      Height.logHeight v+Height.logHeight w-C≤Height.logHeight (symmetric v w) := by
  obtain ⟨c,hc⟩ := Height.logHeight_eval_ge' (M := 1) (N := 1)
    (q := fun ijkl => recoverForm ijkl.1 ijkl.2) (fun ijkl => recover_homogeneous ijkl.1 ijkl.2)
  refine ⟨-c,fun {v w} hv hw => ?_⟩
  have E := hc symForm (x := tensor v w) (recover_eval v w)
  have he : (fun ij => (symForm ij).eval (tensor v w))=symmetric v w := funext (sym_eval v w)
  have ht : Height.logHeight (tensor v w)=Height.logHeight v+Height.logHeight w :=
    Height.logHeight_fun_mul_eq hv hw
  rw [he,ht] at E
  norm_num only [Nat.cast_one,one_mul] at E
  linarith

/-- A projective formula for doubling and a homogeneous Bézout certificate
on the displayed coordinate tuples. The certificate is evaluated only on
these tuples, allowing multiples of the Kummer equation to be discarded. -/
structure DuplicationCertificate where
  form : Fin 4 → MvPolynomial (Fin 4) ℚ
  degree : ℕ
  bezoutCoeffs : Fin 4 × Fin 4 → MvPolynomial (Fin 4) ℚ
  homogeneous : ∀ i, (bezoutCoeffs i).IsHomogeneous degree
  evaluates : ∀ x : AffinePicard, ∃ a : ℚ, a≠0 ∧
    (fun j => (form j).eval (vector x))=a • vector (2 • x)
  bezout : ∀ (x : AffinePicard) (i : Fin 4),
    ∑ j, (bezoutCoeffs (i,j)).eval (vector x)*(form j).eval (vector x)=(vector x i)^(degree+4)

theorem doubling_lower_of_certificate (cert : DuplicationCertificate) :
    ∃ C : ℝ, ∀ x, 4*kummerHeight x-C≤kummerHeight (2 • x) := by
  obtain ⟨c,hc⟩ := Height.logHeight_eval_ge' (M := cert.degree) (N := 4) cert.homogeneous
  refine ⟨-c,fun x => ?_⟩
  obtain ⟨a,ha,ev⟩ := cert.evaluates x
  have H := hc cert.form (x := vector x) (cert.bezout x)
  rw [ev,Height.logHeight_smul_eq_logHeight _ ha,←height_vector,←height_vector] at H
  norm_num at H
  linarith

/-- A degree-two formula specializing the biquadratic form at a fixed
translation point. The output is the symmetric coordinate tensor up to scale. -/
structure TranslationCertificate (t : AffinePicard) where
  form : PairIndex → MvPolynomial (Fin 4) ℚ
  homogeneous : ∀ i, (form i).IsHomogeneous 2
  evaluates : ∀ x : AffinePicard, ∃ a : ℚ, a≠0 ∧
    (fun j => (form j).eval (vector x))=a • symmetric (vector (x+t)) (vector (x-t))

theorem translation_bound_of_certificate {t : AffinePicard} (cert : TranslationCertificate t) :
    ∃ C : ℝ, ∀ x, kummerHeight x≤2*kummerHeight (t+x)+C := by
  obtain ⟨C,hC⟩ := Height.logHeight_eval_le' cert.homogeneous
  obtain ⟨D,hD⟩ := symmetric_height_lower
  refine ⟨C+D,fun x => ?_⟩
  let y := t+x
  obtain ⟨a,ha,ev⟩ := cert.evaluates y
  have H := hC (vector y)
  rw [ev,Height.logHeight_smul_eq_logHeight _ ha,←height_vector] at H
  have E := hD (v := vector (y+t)) (w := vector (y-t))
    (coordinates_ne_zero _) (coordinates_ne_zero _)
  rw [←height_vector,←height_vector,show y-t=x by dsimp [y]; abel] at E
  rw [show y-t=x by dsimp [y]; abel] at H
  norm_num at H
  have nonneg := kummerHeight_nonneg (y+t)
  change kummerHeight x≤2*kummerHeight y+(C+D)
  linarith

/-- The outstanding height work can be expressed entirely in certificates
for duplication and for the four translates. -/
theorem moduleFinite_of_polynomial_certificates {T P : AffinePicard} (cosets : FourCosets T P)
    (dup : DuplicationCertificate)
    (translate : ∀ t∈CosetRepresentatives T P, t≠0 → TranslationCertificate t) :
    Module.Finite ℤ AffinePicard := by
  classical
  obtain ⟨C,hC⟩ := doubling_lower_of_certificate dup
  let S := CosetRepresentatives T P
  have bounds (t : AffinePicard) (ht : t∈S) :
      ∃ D : ℝ, ∀ x, kummerHeight x≤2*kummerHeight (t+x)+D := by
    by_cases zero : t=0
    · subst t
      refine ⟨0,fun x => ?_⟩
      rw [zero_add,add_zero]
      linarith [kummerHeight_nonneg x]
    · exact translation_bound_of_certificate (translate t ht zero)
  let c (t : AffinePicard) : ℝ := if ht : t∈S then (bounds t ht).choose else 0
  have hs : S.Finite := by simp [S,CosetRepresentatives]
  have hn : S.Nonempty := ⟨0,by simp [S,CosetRepresentatives]⟩
  obtain ⟨t,_,htop⟩ := S.exists_max_image c hs hn
  refine moduleFinite_of_kummer_estimates cosets (max C (c t)) ?_ ?_
  · intro x
    linarith [hC x,le_max_left C (c t)]
  · intro u hu x
    have H := (bounds u hu).choose_spec x
    have E : c u=(bounds u hu).choose := dif_pos hu
    rw [←E] at H
    exact H.trans (add_le_add (le_refl _) ((htop u hu).trans (le_max_right C (c t))))

#print axioms symmetric_height_lower
#print axioms doubling_lower_of_certificate
#print axioms translation_bound_of_certificate
#print axioms moduleFinite_of_polynomial_certificates

end
end MagicSquareCenter.MixedMordellWeil

