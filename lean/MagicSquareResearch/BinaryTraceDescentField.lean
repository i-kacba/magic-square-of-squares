import MagicSquareResearch.BinaryTraceDescentOrder
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The cubic field and its integral coordinates for the class 17 descent. -/
namespace BinaryTraceDescent.CubicField

open Polynomial Matrix
open scoped NumberField

noncomputable def poly (R : Type*) [CommRing R] : R[X] := X^3 + X^2 + C 2 * X + 1

@[simp] theorem eval_poly (x : ℚ) : (poly ℚ).eval x = cubic x := by simp [poly,cubic]

theorem eval₂_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : S) :
    (poly R).eval₂ f x = cubic x := by
  simp only [poly,cubic,eval₂_add,eval₂_X_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_one,
    eval₂_ofNat,map_ofNat]

theorem poly_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (poly R).natDegree = 3 := by
  unfold poly
  compute_degree!

theorem rational_irreducible : Irreducible (poly ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly_natDegree]; decide
  · intro x h
    apply normalized_cubic_no_root x
    have H : (poly ℚ).eval x = 0 := h
    rw [eval_poly] at H
    unfold cubic at H
    linear_combination H

instance : Fact (Irreducible (poly ℚ)) := ⟨rational_irreducible⟩

abbrev K := AdjoinRoot (poly ℚ)
abbrev O := 𝓞 K

noncomputable def alpha : K := AdjoinRoot.root (poly ℚ)

theorem alpha_relation : cubic alpha = 0 := by
  rw [← eval₂_poly (AdjoinRoot.of (poly ℚ)) alpha]
  exact AdjoinRoot.eval₂_root (poly ℚ)

noncomputable def power : PowerBasis ℚ K :=
  AdjoinRoot.powerBasis rational_irreducible.ne_zero

instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := power.finite

@[simp] theorem power_dim : power.dim = 3 := poly_natDegree ℚ

theorem degree : Module.finrank ℚ K = 3 := power.finrank.trans power_dim

noncomputable def rationalBasis : Module.Basis (Fin 3) ℚ K :=
  power.basis.reindex (finCongr power_dim)

theorem rationalBasis_apply (i : Fin 3) : rationalBasis i = alpha ^ i.val := by
  rw [rationalBasis,Module.Basis.reindex_apply, power.basis_eq_pow]
  rfl

theorem alpha_integral : IsIntegral ℤ alpha := by
  refine ⟨poly ℤ, ?_, ?_⟩
  · unfold poly
    monicity <;> decide
  · rw [eval₂_poly]
    exact alpha_relation

noncomputable def root : O := ⟨alpha,alpha_integral⟩

@[simp] theorem coe_root : (root:K) = alpha := rfl

theorem root_relation : cubic root = 0 := by
  apply NumberField.RingOfIntegers.coe_injective
  simpa [cubic,map_ofNat] using alpha_relation

noncomputable def coords (u v w : ℚ) : K := interpret alpha ((u:K),(v:K),(w:K))

private theorem coords_mul (a b c u v w : ℚ) :
    coords a b c * coords u v w =
      let t := mulCoeffs (a,b,c) (u,v,w)
      coords t.1 t.2.1 t.2.2 := by
  unfold coords
  rw [← interpret_mul alpha_relation]
  simp only [mulCoeffs,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]

set_option maxHeartbeats 600000 in
theorem repr_interpret (u v w : ℚ) (i : Fin 3) :
    rationalBasis.repr (coords u v w) i = ![u,v,w] i := by
  have E : coords u v w =
      u • rationalBasis 0 + v • rationalBasis 1 + w • rationalBasis 2 := by
    simp [coords,interpret,rationalBasis_apply,Algebra.smul_def]
  rw [E]
  fin_cases i <;>
    simp [Module.Basis.repr_self,Matrix.cons_val_two]

theorem leftMulMatrix_formula (u v w : ℚ) :
    Algebra.leftMulMatrix rationalBasis (coords u v w) =
      !![u, -w, -v+w; v, u-2*w, -2*v+w; w, v-w, u-v-w] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have eq (j : Fin 3) : rationalBasis j =
      coords (![1,0,0] j) (![0,1,0] j) (![0,0,1] j) := by
    fin_cases j <;> simp [coords,interpret,rationalBasis_apply,Matrix.cons_val_two]
  rw [eq,coords_mul]
  fin_cases j <;> fin_cases i <;>
    simp [mulCoeffs, repr_interpret, Matrix.cons_val_two]

theorem norm_interpret (u v w : ℚ) :
    Algebra.norm ℚ (coords u v w) =
      ( !![u, -w, -v+w; v, u-2*w, -2*v+w; w, v-w, u-v-w] : Matrix (Fin 3) (Fin 3) ℚ).det := by
  rw [Algebra.norm_eq_matrix_det rationalBasis,leftMulMatrix_formula]

theorem norm_numerator (A D : ℚ) :
    Algebra.norm ℚ ((A:ℚ) • (1:K) - D • alpha) = A^3+D*(A+D)^2 := by
  have E : (A:ℚ) • (1:K) - D • alpha = coords A (-D) 0 := by
    simp [coords,interpret,Algebra.smul_def,sub_eq_add_neg]
  rw [E,norm_interpret,Matrix.det_fin_three]
  simp [Matrix.cons_val_two]
  ring

theorem trace_interpret (u v w : ℚ) :
    Algebra.trace ℚ K (coords u v w) = 3*u-v-3*w := by
  rw [Algebra.trace_eq_matrix_trace rationalBasis,leftMulMatrix_formula]
  simp [Matrix.trace,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem rational_basis_discr : Algebra.discr ℚ rationalBasis = -23 := by
  have a3 : alpha^3 = -1-2*alpha-alpha^2 := by
    have H := alpha_relation
    unfold cubic at H
    linear_combination H
  have a4 : alpha^4 = 1+alpha-alpha^2 := by
    have H := alpha_relation
    unfold cubic at H
    linear_combination (alpha-1)*H
  have a0' : alpha^0 = coords 1 0 0 := by simp [coords,interpret]
  have a1' : alpha^1 = coords 0 1 0 := by simp [coords,interpret]
  have a2' : alpha^2 = coords 0 0 1 := by simp [coords,interpret]
  have a3' : alpha^3 = coords (-1) (-2) (-1) := by rw [a3]; simp [coords,interpret]; ring
  have a4' : alpha^4 = coords 1 1 (-1) := by rw [a4]; simp [coords,interpret]; ring
  have t0 : Algebra.trace ℚ K (alpha^0) = 3 := by rw [a0',trace_interpret]; norm_num
  have t1 : Algebra.trace ℚ K (alpha^1) = -1 := by rw [a1',trace_interpret]; norm_num
  have t2 : Algebra.trace ℚ K (alpha^2) = -3 := by rw [a2',trace_interpret]; norm_num
  have t3 : Algebra.trace ℚ K (alpha^3) = 2 := by rw [a3',trace_interpret]; norm_num
  have t4 : Algebra.trace ℚ K (alpha^4) = 5 := by rw [a4',trace_interpret]; norm_num
  have tr : Algebra.traceMatrix ℚ rationalBasis = !![3,-1,-3;-1,-3,2;-3,2,5] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      rationalBasis_apply, rationalBasis_apply, ← pow_add]
    fin_cases i <;> fin_cases j <;>
      first | exact t0 | exact t1 | exact t2 | exact t3 | exact t4
  rw [Algebra.discr_def,tr,Matrix.det_fin_three]
  norm_num [Matrix.cons_val_two]

#print axioms rational_irreducible
#print axioms root_relation
#print axioms norm_numerator
#print axioms rational_basis_discr
end BinaryTraceDescent.CubicField

