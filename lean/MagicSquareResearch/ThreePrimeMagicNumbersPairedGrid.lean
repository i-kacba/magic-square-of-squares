import MagicSquareResearch.ThreePrimeMagicNumbersPhysical
import MagicSquareResearch.ThreePrimeMagicNumbersPaired

/-! Transport of the hypotheses of the pinned paired-phase theorem.
Its curve arguments are an explicit external premise here. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit MagicSquareCenter

def EdgeMagnitudes (u : Fin 4 → ℂ) : Prop :=
  let a := |(u 0).im|
  let b := |(u 1).im|
  let c := |(u 2).im|
  let d := |(u 3).im|
  (c=a+b ∧ d=|a-b|) ∨ (c=|a-b| ∧ d=a+b)

def PairedHypotheses (u : Fin 4 → ℂ) : Prop :=
  (∀ j, CircleSquare (u j)) ∧ (∀ j, (u j).im ≠ 0) ∧
  Function.Injective (fun j => |(u j).im|) ∧ EdgeMagnitudes u

/-- The used branch of the pinned theorem. The exact product equality
is sufficient and uses the identity choice of individual conjugations. -/
def PairedPhaseObstruction : Prop :=
  ∀ (u : Fin 4 → ℂ) (i : Fin 4 → Fin 4), PairedHypotheses u →
    Function.Injective i → (u (i 0)*u (i 1))^4 ≠ (u (i 2)*u (i 3))^3

private theorem abs_pair (x y : ℤ) :
    SamePair |x+y| |x-y| (|x|+|y|) |(|x|-|y|)| := by
  unfold SamePair
  simp only [abs_eq_max_neg]
  omega

private theorem layout_magnitudes {a b c d : ℤ} (h : Layout a b c d) :
    SamePair |c| |d| (|a|+|b|) |(|a|-|b|)| := by
  obtain ⟨x,y,ha,hb,hc,hd⟩ := h
  have E := abs_pair x y
  simpa only [abs_eq_abs.mpr ha,abs_eq_abs.mpr hb,
    (abs_eq_abs.mpr hc).symm,(abs_eq_abs.mpr hd).symm] using E

/-- The unit-circle squares are represented by rational coordinates,
and their imaginary magnitudes satisfy all four layout and distinctness conditions. -/
theorem paired_hypotheses_of_grid (m : Paired) {p q r e : ℕ} (he : e=p^2*q*r) (ep : e≠0)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    {x y : ℤ} (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    (fit : Physical.Fits (namedWord m.name a b c) x y) :
    PairedHypotheses (fun j => direction e (namedWord m.name a b c j)) := by
  let w := namedWord m.name a b c
  obtain ⟨nz,inj⟩ := magnitudes_of_fits distinct fit
  have epR : (e:ℝ)≠0 := by exact_mod_cast ep
  have denom : (e:ℝ)^2≠0 := pow_ne_zero _ epR
  have magnitude (j : Fin 4) :
      |(direction e (w j)).im| = ((|offset (w j)| : ℤ):ℝ)/(e:ℝ)^2 := by
    rw [direction_im,abs_div,abs_of_nonneg (sq_nonneg (e:ℝ)),Int.cast_abs]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    apply direction_circle_square ep
    rw [paired_word_norm,na,nb,nc,he]
    push_cast
    ring
  · intro j h
    rw [direction_im] at h
    exact nz j (by exact_mod_cast ((div_eq_zero_iff.mp h).resolve_right denom))
  · intro i j h
    apply inj
    have H : |(direction e (w i)).im| = |(direction e (w j)).im| := h
    rw [magnitude,magnitude,div_left_inj' denom] at H
    exact_mod_cast H
  · change EdgeMagnitudes (fun j => direction e (w j))
    simp only [EdgeMagnitudes,magnitude]
    have L := layout_magnitudes (layout_of_fits fit)
    have H (s t : ℤ) : ((|s-t| : ℤ):ℝ)/(e:ℝ)^2 =
        |(s:ℝ)/(e:ℝ)^2-(t:ℝ)/(e:ℝ)^2| := by
      rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (e:ℝ)),Int.cast_abs,Int.cast_sub]
    simp only [←H,←add_div,←Int.cast_add]
    rcases L with ⟨L0,L1⟩|⟨L0,L1⟩
    · exact Or.inl ⟨by rw [L0],by rw [L1]⟩
    · exact Or.inr ⟨by rw [L0],by rw [L1]⟩

/-- Conditional only on the common external paired-phase theorem.
The weight and grid specialization uses the actual named columns. -/
theorem primitive_grid_avoids_paired_of_obstruction (obstruction : PairedPhaseObstruction)
    (m : Paired) {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {x y : ℤ} (distinct : (grid ((e:ℤ)^2) x y).Injective2)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ Physical.Fits (namedWord m.name a b c) x y := by
  intro fit
  have ep : e≠0 := by rw [he]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero) hr.ne_zero
  have input := paired_hypotheses_of_grid m he ep na nb nc distinct fit
  exact obstruction _ m.indices input (indices_injective m)
    (paired_product_relation m he hp.ne_zero hq.ne_zero hr.ne_zero na nb nc)

#print axioms paired_hypotheses_of_grid
#print axioms primitive_grid_avoids_paired_of_obstruction
end ThreePrimeResidual.MagicNumbers

