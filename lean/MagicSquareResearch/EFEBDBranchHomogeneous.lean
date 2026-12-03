import MagicSquareResearch.EFEBDBranchCertificate
import Mathlib.Algebra.Polynomial.Homogenize

/-! The binary discriminant on the projective x-line has degree 48. -/

namespace EFEBDBranch
open Polynomial

private theorem list_degree_le {xs : List ℤ} {n : ℕ} (h : xs.length ≤ n+1) :
    (Coeffs.poly xs).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Coeffs.coeff_poly, List.getElem?_eq_none (by omega)]
  rfl

private theorem model_degrees (isD s t v : Bool) :
    let q := model isD s t v
    q.a.natDegree ≤ 8 ∧ q.b.natDegree ≤ 8 ∧ q.c.natDegree ≤ 8 ∧
      q.d.natDegree ≤ 8 ∧ q.e.natDegree ≤ 8 := by
  dsimp [model, Five.map]
  refine ⟨list_degree_le ?_, list_degree_le ?_, list_degree_le ?_,
    list_degree_le ?_, list_degree_le ?_⟩ <;> cases isD <;> simp [modelLists]

/-- Homogenize each of the five y-coefficients to x-degree eight before
taking the discriminant of the binary quartic. -/
noncomputable def binaryDiscr27 (isD s t v : Bool) : MvPolynomial (Fin 2) ℤ :=
  let q := (model isD s t v).map (fun c => c.homogenize 8)
  discr27 q.a q.b q.c q.d q.e

private theorem invariantI_homogeneous {a b c d e : MvPolynomial (Fin 2) ℤ}
    (ha : a.IsHomogeneous 8) (hb : b.IsHomogeneous 8) (hc : c.IsHomogeneous 8)
    (hd : d.IsHomogeneous 8) (he : e.IsHomogeneous 8) :
    (invariantI a b c d e).IsHomogeneous 16 := by
  simpa only [invariantI, map_ofNat] using
    (((ha.C_mul (12:ℤ)).mul he).add (hc.pow 2)).sub ((hb.C_mul (3:ℤ)).mul hd)

private theorem invariantJ_homogeneous {a b c d e : MvPolynomial (Fin 2) ℤ}
    (ha : a.IsHomogeneous 8) (hb : b.IsHomogeneous 8) (hc : c.IsHomogeneous 8)
    (hd : d.IsHomogeneous 8) (he : e.IsHomogeneous 8) :
    (invariantJ a b c d e).IsHomogeneous 24 := by
  simpa only [invariantJ, map_ofNat] using
    ((((((ha.C_mul (72:ℤ)).mul hc).mul he).add
      (((hb.C_mul (9:ℤ)).mul hc).mul hd)).sub
      ((ha.C_mul (27:ℤ)).mul (hd.pow 2))).sub
      (((hb.pow 2).C_mul (27:ℤ)).mul he)).sub ((hc.pow 3).C_mul (2:ℤ))

theorem binaryDiscr27_homogeneous (isD s t v : Bool) :
    (binaryDiscr27 isD s t v).IsHomogeneous 48 := by
  let q := model isD s t v
  have ha := Polynomial.isHomogeneous_homogenize (n := 8) q.a
  have hb := Polynomial.isHomogeneous_homogenize (n := 8) q.b
  have hc := Polynomial.isHomogeneous_homogenize (n := 8) q.c
  have hd := Polynomial.isHomogeneous_homogenize (n := 8) q.d
  have he := Polynomial.isHomogeneous_homogenize (n := 8) q.e
  have hI := invariantI_homogeneous ha hb hc hd he
  have hJ := invariantJ_homogeneous ha hb hc hd he
  simpa only [binaryDiscr27, Five.map, discr27, q, map_ofNat] using
    ((hI.pow 3).C_mul (4:ℤ)).sub (hJ.pow 2)

theorem binaryDiscr27_eq (isD s t v : Bool) :
    binaryDiscr27 isD s t v = (discPolynomial isD s t v).homogenize 48 := by
  symm
  apply homogenize_eq_of_isHomogeneous (binaryDiscr27_homogeneous isD s t v)
  obtain ⟨ha, hb, hc, hd, he⟩ := model_degrees isD s t v
  simp [binaryDiscr27, Five.map, discPolynomial, discr27, invariantI, invariantJ, ha, hb, hc, hd, he]

theorem binaryDiscr27_ne_zero (isD s t v : Bool) : binaryDiscr27 isD s t v ≠ 0 := by
  have h : (fullList isD s t v).length ≤ 48+1 := by
    cases isD <;> cases s <;> cases t <;> cases v <;> decide +kernel
  have hdegree : (discPolynomial isD s t v).natDegree ≤ 48 := by
    rw [disc_polynomial_coefficients]
    exact list_degree_le h
  have hred : reducedDisc isD s t v ≠ 0 := by
    intro hz
    exact reducedDisc_constant_ne_zero isD s t v (by simp [hz])
  have hdisc : discPolynomial isD s t v ≠ 0 := by
    rw [disc_factor]
    cases isD <;> simp [hred]
  rw [binaryDiscr27_eq]
  exact (homogenize_eq_zero_iff hdegree).not.mpr hdisc

theorem binaryDiscr27_totalDegree (isD s t v : Bool) :
    (binaryDiscr27 isD s t v).totalDegree = 48 :=
  (binaryDiscr27_homogeneous isD s t v).totalDegree (binaryDiscr27_ne_zero isD s t v)

/-- At D the degree-48 discriminant carries the two boundary factors. -/
theorem D_binary_factor (s t v : Bool) :
    binaryDiscr27 true s t v =
      (MvPolynomial.X 0)^2 * (MvPolynomial.X 1)^2 * (reducedDisc true s t v).homogenize 44 := by
  have hn : (reducedDisc true s t v).natDegree ≤ 44 := (D_discriminant s t v).2.1.le
  rw [binaryDiscr27_eq, (D_discriminant s t v).1, show (48:ℕ) = 4+44 by decide,
    homogenize_mul _ _ (show (X^2 : ℤ[X]).natDegree ≤ 4 by norm_num) hn,
    homogenize_X_pow (by decide : 2 ≤ 4)]

end EFEBDBranch
