import MagicSquareResearch.OneInteriorFourThreeSigns

/-! The sign catalogue applied to both equations of the physical grid. -/
namespace MagicSquareCenter.OneInteriorFourThree
open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open GaussianWords PhaseRelations OneInteriorPhase

def caseColumns (i : Fin 12) : Fin 4 → Fin 4 :=
  if i.val < 4 then ![0,3,1,2]
  else if i.val < 8 then ![1,3,0,2]
  else ![2,3,0,1]

def caseSigns (i : Fin 12) : Fin 4 → Bool :=
  if i.val < 4 then
    ![false, decide (i.val < 2), decide (i.val % 2 = 0), decide (i.val % 2 = 1)]
  else
    ![false, decide (i.val % 4 < 2), decide (i.val % 2 = 0), true]

private theorem case_errors (i : Fin 12) (r : Fin 4 → G) :
    let v := fun j => (signI (caseSigns i j) : G) * r (caseColumns i j)
    sumError v = sumCut i r ∧ diffError v = diffCut i r := by
  fin_cases i <;>
    norm_num [caseColumns, caseSigns, sumError, diffError, sumCut, diffCut, signI,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    constructor <;> ring

/-- After conjugating the canonical columns 2 and 3 to orient the middle
block, the listed signed offsets cannot satisfy both grid equations. -/
theorem signed_grid_case_excluded (i : Fin 12) {P : G} {A : Fin 3 → G} {a b : ℤ}
    (blocks : Blocks A) (pPrim : EFEComposite.Primitive P)
    (pOdd : Odd (normZ P)) (pBig : 1 < normZ P)
    (pCop : ∀ t, (normZ P).natAbs.Coprime (normZ (A t)).natAbs)
    (fit : ∀ j, signI (caseSigns i j) *
      offset ((A 1)^2 * residualWord P A (caseColumns i j)) = directions a b j) : False := by
  let r := fun j => (residualWord P A j)^2
  let v := fun j => (signI (caseSigns i j) : G) * r (caseColumns i j)
  have Ef (j : Fin 4) : ((A 1)^4 * v j).im = directions a b j := by
    have H : (A 1)^4 * v j =
        (signI (caseSigns i j) : G) * ((A 1)^2 * residualWord P A (caseColumns i j))^2 := by
      unfold v r
      ring
    rw [H]
    simpa only [Zsqrtd.im_mul, Zsqrtd.im_intCast, Zsqrtd.re_intCast, zero_mul, add_zero, offset] using fit j
  have E₁ : (A 1)^4 * sumError v = (A 1)^4 * v 2 - ((A 1)^4 * v 0 + (A 1)^4 * v 1) := by
    unfold sumError
    ring
  have E₂ : (A 1)^4 * diffError v = (A 1)^4 * v 3 - ((A 1)^4 * v 0 - (A 1)^4 * v 1) := by
    unfold diffError
    ring
  have L : ((A 1)^4 * sumError v).im = 0 := by
    simp [E₁, Zsqrtd.im_sub, Zsqrtd.im_add, Ef, directions]
  have R : ((A 1)^4 * diffError v).im = 0 := by
    simp [E₂, Zsqrtd.im_sub, Ef, directions]
  have Bn : A 1 ≠ 0 := by
    intro h
    have E := blocks.big 1
    rw [h, show normZ (0 : G) = 0 by decide] at E
    omega
  have Cp := (cop_conj (blocks.primitive 1) (blocks.odd 1)).symm
  have pos : 0 < withoutMiddle P A := by
    unfold withoutMiddle
    exact mul_pos (mul_pos (pow_pos (zero_lt_one.trans pBig) 2)
      (zero_lt_one.trans (blocks.big 0))) (zero_lt_one.trans (blocks.big 2))
  have N (j : Fin 4) : normZ (v j) = (withoutMiddle P A)^4 := by
    change normZ ((signI (caseSigns i j) : G) * (residualWord P A (caseColumns i j))^2) = _
    rw [normZ_mul, normZ_pow, residual_norm]
    have Z : normZ (signI (caseSigns i j) : G) = 1 := by cases caseSigns i j <;> decide
    rw [Z, one_mul]
    ring
  have lock := (exact_recovery Bn Cp (pow_pos pos 4) N L R).1
  obtain ⟨left, right⟩ := case_errors i r
  change sumError v = _ at left
  change diffError v = _ at right
  rw [left, right] at lock
  exact excluded_signed_case i blocks pPrim pOdd pBig pCop lock

#print axioms signed_grid_case_excluded
end MagicSquareCenter.OneInteriorFourThree

