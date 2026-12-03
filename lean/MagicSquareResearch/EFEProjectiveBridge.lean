import MagicSquareResearch.EFEFullPrime
import MagicSquareResearch.EFEProjectiveCore

/-! The finite projective determinant is the reduction of the exact EFE frame. -/

namespace ThreePrimeResidual.EFEProjective

open FullPrime EFEFullPrime

def pattern (d : Bool) : Pattern := if d then .D else .B

@[simp] theorem reduce_column (l : ℕ) (d : Bool) (a c : G) (j : Fin 4) :
    reduce l (strippedColumn (pattern d) a c j) = columns d (reduce l a) (reduce l c) j := by
  cases d <;> fin_cases j <;>
    norm_num [pattern, strippedColumn, baseColumn, pWeight, qPositive, rWeight, strip,
      factor, columns, star_mul, star_pow, mul_pow, pow_mul, Int.toNat] <;> ring

theorem determinant_reduces (l : ℕ) (d : Bool) (a c : G) (s t v : Bool) :
    determinant (columns d (reduce l a) (reduce l c)) s t v =
      (proj (errorPlus (strippedColumn (pattern d) a c) s t)
        (errorMinus (strippedColumn (pattern d) a c) s v) : ZMod l) := by
  let z := strippedColumn (pattern d) a c
  have hc : columns d (reduce l a) (reduce l c) = fun j => reduce l (z j) :=
    funext fun j => (reduce_column l d a c j).symm
  have hS : reduce l (errorPlus z s t) =
      reduce l (z 0) + signed s (reduce l (z 1)) - signed t (reduce l (z 2)) := by
    cases s <;> cases t <;> simp [errorPlus, signed]
  have hT : reduce l (errorMinus z s v) =
      reduce l (z 0) - signed s (reduce l (z 1)) - signed v (reduce l (z 3)) := by
    cases s <;> cases v <;> simp [errorMinus, signed]
  rw [hc]
  simp only [determinant]
  rw [← hS, ← hT]
  simp [proj, Zsqrtd.im_mul, z, sub_eq_add_neg]

/-- The signed layout for B or D with the same four columns as `exact_frame`. -/
def HasLayout (d : Bool) (a b c : G) : Prop :=
  let w := fun j => offset (EFEFullPrime.column (pattern d) a b c j)
  Layout (w 0) (w 1) (w 2) (w 3)

theorem layout_determinants {q : ℕ} (hq : q.Prime) (qo : q % 2 = 1)
    {d : Bool} {a b c : G} (nb : normZ b = q) (ao : Odd (normZ a)) (co : Odd (normZ c))
    (h : HasLayout d a b c) :
    ∃ s t v : Bool, ∀ l : ℕ, determinant (columns d (reduce l a) (reduce l c)) s t v = 0 := by
  obtain ⟨s,t,v,det,_,_,_⟩ := (exact_frame hq qo (pattern d) nb ao co).mp h
  refine ⟨s,t,v,fun l => ?_⟩
  rw [determinant_reduces, det, Int.cast_zero]

/-- Each of the eight sign choices may use a different auxiliary prime. -/
def Certificate (d : Bool) (a : G) : Prop :=
  ∀ s t v : Bool, ∃ l : ℕ, l.Prime ∧ NoRoot d (reduce l a) s t v

theorem no_layout_of_certificate {q r : ℕ} (hq : q.Prime) (qo : q % 2 = 1) (hr : r.Prime)
    {d : Bool} {a b c : G} (nb : normZ b = q) (nc : normZ c = r)
    (ao : Odd (normZ a)) (co : Odd (normZ c))
    (cert : Certificate d a) : ¬ HasLayout d a b c := by
  intro h
  obtain ⟨s,t,v,det⟩ := layout_determinants hq qo nb ao co h
  obtain ⟨l,hl,cert⟩ := cert s t v
  let _ : Fact l.Prime := ⟨hl⟩
  exact noRoot_of_primitive (reduce_ne_zero_of_prime_norm hl.one_lt hr nc) cert (det l)

end ThreePrimeResidual.EFEProjective
