import MagicSquareResearch.EFEBDBranchModel
import MagicSquareResearch.EFEBDBranchData

/-! Kernel-checked identities and mod-13 Bézout certificates for all signs. -/

namespace EFEBDBranch
open Polynomial

private def discrList (q : Five (List ℤ)) : List ℤ :=
  let I := Coeffs.sub (Coeffs.add (Coeffs.mul (Coeffs.mul [12] q.a) q.e)
    (Coeffs.pow q.c 2)) (Coeffs.mul (Coeffs.mul [3] q.b) q.d)
  let J := Coeffs.sub (Coeffs.sub (Coeffs.sub (Coeffs.add
    (Coeffs.mul (Coeffs.mul (Coeffs.mul [72] q.a) q.c) q.e)
    (Coeffs.mul (Coeffs.mul (Coeffs.mul [9] q.b) q.c) q.d))
    (Coeffs.mul (Coeffs.mul [27] q.a) (Coeffs.pow q.d 2)))
    (Coeffs.mul (Coeffs.mul [27] (Coeffs.pow q.b 2)) q.e))
    (Coeffs.mul [2] (Coeffs.pow q.c 3))
  Coeffs.sub (Coeffs.mul [4] (Coeffs.pow I 3)) (Coeffs.pow J 2)

private theorem discrList_sound (q : Five (List ℤ)) :
    Coeffs.poly (discrList q) =
      discr27 (Coeffs.poly q.a) (Coeffs.poly q.b) (Coeffs.poly q.c)
        (Coeffs.poly q.d) (Coeffs.poly q.e) := by
  norm_num [discrList, discr27, invariantI, invariantJ]

def reducedList (isD s t v : Bool) : List ℤ := (certificateData isD s t v).coefficients

def fullList (isD s t v : Bool) : List ℤ :=
  let xs := reducedList isD s t v
  if isD then 0 :: 0 :: (xs ++ List.replicate 2 0) else xs

noncomputable def reducedDisc (isD s t v : Bool) : ℤ[X] :=
  Coeffs.poly (reducedList isD s t v)

def reducedDegree (isD : Bool) : ℕ := if isD then 44 else 48

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem reflected_identity (isD s t v : Bool) :
    discrList (modelLists isD (sign s) (sign t) (sign v)) = fullList isD s t v := by
  cases isD <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem disc_polynomial_coefficients (isD s t v : Bool) :
    discPolynomial isD s t v = Coeffs.poly (fullList isD s t v) := by
  rw [← reflected_identity, discrList_sound]
  rfl

theorem disc_factor (isD s t v : Bool) :
    discPolynomial isD s t v =
      if isD then X^2 * reducedDisc isD s t v else reducedDisc isD s t v := by
  rw [disc_polynomial_coefficients]
  cases isD
  · rfl
  · change C (0 : ℤ) + X * (C 0 + X *
      Coeffs.poly (reducedList true s t v ++ List.replicate 2 0)) =
        X^2 * Coeffs.poly (reducedList true s t v)
    rw [Coeffs.poly_append_zeros]
    simp [pow_two, mul_assoc]

private theorem integral_checks (isD s t v : Bool) :
    let xs := reducedList isD s t v
    let n := reducedDegree isD
    xs.length = n + 1 ∧ xs[n]?.getD 0 ≠ 0 ∧ xs[0]?.getD 0 ≠ 0 := by
  cases isD <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem reducedDisc_degree (isD s t v : Bool) :
    (reducedDisc isD s t v).natDegree = reducedDegree isD :=
  Coeffs.degree_eq (integral_checks isD s t v).1 (integral_checks isD s t v).2.1

theorem reducedDisc_constant_ne_zero (isD s t v : Bool) :
    (reducedDisc isD s t v).coeff 0 ≠ 0 := by
  rw [reducedDisc, Coeffs.coeff_poly]
  exact (integral_checks isD s t v).2.2

private def modList (xs : List ℤ) : List (ZMod 13) := xs.map (Int.castRingHom (ZMod 13))

private theorem modular_checks (isD s t v : Bool) :
    let xs := modList (reducedList isD s t v)
    let zs := Coeffs.diff xs
    let n := reducedDegree isD
    xs.length = n + 1 ∧ xs[n]?.getD 0 ≠ 0 ∧
      zs.length = (n-1)+1 ∧ zs[n-1]?.getD 0 ≠ 0 := by
  cases isD <;> cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem modular_bezout (isD s t v : Bool) :
    let row := certificateData isD s t v
    let z := Coeffs.bezoutProduct
      (modList row.coefficients) (modList row.u) (modList row.v)
    z = 1 :: List.replicate (z.length-1) 0 := by
  cases isD <;> cases s <;> cases t <;> cases v <;> decide +kernel

/-- All reduced discriminants are separable over Q. -/
theorem reducedDisc_separable (isD s t v : Bool) :
    ((reducedDisc isD s t v).map (Int.castRingHom ℚ)).Separable := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let f := reducedDisc isD s t v
  let xs := modList (reducedList isD s t v)
  let φ := Int.castRingHom (ZMod 13)
  have f0 : f ≠ 0 := fun h =>
    reducedDisc_constant_ne_zero isD s t v (by change f.coeff 0 = 0; simp [h])
  have he : Coeffs.poly xs = f.map φ :=
    Coeffs.poly_map φ (reducedList isD s t v)
  have hd : Coeffs.poly (Coeffs.diff xs) = f.derivative.map φ := by
    rw [Coeffs.poly_diff, he, derivative_map]
  have hc := modular_checks isD s t v
  have hn := Coeffs.degree_eq hc.1 hc.2.1
  have hdn := Coeffs.degree_eq hc.2.2.1 hc.2.2.2
  have hm : (f.map φ).natDegree = f.natDegree := by
    rw [← he, hn]
    exact (reducedDisc_degree isD s t v).symm
  have hdm : (f.derivative.map φ).natDegree = f.derivative.natDegree := by
    rw [← hd, hdn, natDegree_derivative, reducedDisc_degree isD s t v]
  have hcop := Coeffs.bezout_sound (modular_bezout isD s t v)
  change IsCoprime (Coeffs.poly xs) (derivative (Coeffs.poly xs)) at hcop
  rw [he, derivative_map] at hcop
  exact rat_separable_of_modular (l := 13) f0 hm hdm hcop

theorem reducedDisc_squarefree (isD s t v : Bool) :
    Squarefree ((reducedDisc isD s t v).map (Int.castRingHom ℚ)) :=
  (reducedDisc_separable isD s t v).squarefree

theorem B_discriminant (s t v : Bool) :
    (discPolynomial false s t v).natDegree = 48 ∧
      Squarefree ((discPolynomial false s t v).map (Int.castRingHom ℚ)) := by
  rw [disc_factor]
  exact ⟨reducedDisc_degree false s t v, reducedDisc_squarefree false s t v⟩

theorem D_discriminant (s t v : Bool) :
    discPolynomial true s t v = X^2 * reducedDisc true s t v ∧
      (reducedDisc true s t v).natDegree = 44 ∧
      (reducedDisc true s t v).coeff 0 ≠ 0 ∧
      Squarefree ((reducedDisc true s t v).map (Int.castRingHom ℚ)) := by
  exact ⟨disc_factor true s t v, reducedDisc_degree true s t v,
    reducedDisc_constant_ne_zero true s t v, reducedDisc_squarefree true s t v⟩

/-- The actual, unscaled B discriminant over Q has degree 48 and is squarefree. -/
theorem B_equation_discriminant (s t v : Bool) :
    let f := (equation false s t v : (ℚ[X])[X]).discr
    f.natDegree = 48 ∧ Squarefree f := by
  let f := (equation false s t v : (ℚ[X])[X]).discr
  have E := equation_discr27 false s t v
  have H := B_discriminant s t v
  have hd := congrArg natDegree E
  change (C (27 : ℚ) * f).natDegree =
    ((discPolynomial false s t v).map (Int.castRingHom ℚ)).natDegree at hd
  rw [natDegree_C_mul (by norm_num : (27 : ℚ) ≠ 0),
    natDegree_map_eq_of_injective Int.cast_injective, H.1] at hd
  have hs : Squarefree ((27 : ℚ[X])*f) := E ▸ H.2
  exact ⟨hd, Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hs⟩

/-- The exact D equation's discriminant factors over Q after multiplication by 27. -/
theorem D_equation_discriminant (s t v : Bool) :
    let q := (reducedDisc true s t v).map (Int.castRingHom ℚ)
    27*(equation true s t v : (ℚ[X])[X]).discr = X^2*q ∧
      q.natDegree = 44 ∧ q.coeff 0 ≠ 0 ∧ Squarefree q := by
  have H := D_discriminant s t v
  refine ⟨?_, ?_, ?_, H.2.2.2⟩
  · rw [equation_discr27, H.1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · rw [natDegree_map_eq_of_injective Int.cast_injective]
    exact H.2.1
  · rw [coeff_map]
    intro hz
    apply H.2.2.1
    apply (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
    simpa only [map_zero] using hz

end EFEBDBranch
