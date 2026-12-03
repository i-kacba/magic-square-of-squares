import MagicSquareResearch.Edge01SquareDiskFactors
import MagicSquareResearch.EdgeOtherJacobiansDisks

/-! Equivalent two-square equations for the rational points in the 43-adic disk. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

open EdgeGenusTwo EdgeOtherJacobians

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem rational_factors {x y : ℚ} (xn : x ≠ 0)
    (hy : y^2 = 3*x^2*(21-20*x^4)*(80-77*x^4)) :
    ∃ u v : ℚ, 21-20*x^4=u^2 ∧ 80-77*x^4=3*v^2 := by
  let a := x.num
  let b : ℤ := x.den
  have cop : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using x.reduced)
  have bd : (b:ℚ) ≠ 0 := by
    dsimp [b]
    exact_mod_cast x.den_ne_zero
  have rep : x=(a:ℚ)/(b:ℚ) := by simpa [a,b] using x.num_div_den.symm
  have f : (21-20*x^4)*(b:ℚ)^4=((21*b^4-20*a^4:ℤ):ℚ) := by
    push_cast
    rw [rep]
    field_simp [bd]
  have g : (80-77*x^4)*(b:ℚ)^4=((80*b^4-77*a^4:ℤ):ℚ) := by
    push_cast
    rw [rep]
    field_simp [bd]
  have y' : (y/x)^2=3*(21-20*x^4)*(80-77*x^4) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 xn)
    calc
      x^2*(y/x)^2=y^2 := by field_simp [xn]
      _ = _ := by rw [hy]; ring
  have s : IsSquare (((3*(21*b^4-20*a^4)*(80*b^4-77*a^4)):ℤ):ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(y/x)*(b:ℚ)^4, ?_⟩
    calc
      _ = 3*((21-20*x^4)*(b:ℚ)^4)*((80-77*x^4)*(b:ℚ)^4) := by
        rw [f,g]
        push_cast
        ring
      _ = _ := by rw [mul_pow,y']; ring
  obtain ⟨z,ez⟩ := (Rat.isSquare_intCast_iff.mp s).exists_sq
  obtain ⟨u,v,hu,hv⟩ := integral_factors cop ez
  have hU : (21-20*x^4)*(b:ℚ)^4 = (u:ℚ)^2 := f.trans (by exact_mod_cast hu)
  have hV : (80-77*x^4)*(b:ℚ)^4 = 3*(v:ℚ)^2 := g.trans (by exact_mod_cast hv)
  refine ⟨(u:ℚ)/(b:ℚ)^2,(v:ℚ)/(b:ℚ)^2,?_,?_⟩
  · field_simp [bd]
    linear_combination hU
  · field_simp [bd]
    linear_combination hV

private theorem equation_01 (x : ℚ) :
    quintic (models 0) (x^2) = 3*x^2*(21-20*x^4)*(80-77*x^4) := by
  change 3*x^2*((-20)*((x^2)^2)+21)*((-77)*((x^2)^2)+80) = _
  ring

def QuarticPair43 : Prop :=
  ∀ n d : ℤ, ∀ u v : ℚ, (d : ZMod 43) ≠ 0 →
    (n : ZMod 43)^2=(d : ZMod 43)^2 →
    21-20*((n:ℚ)/(d:ℚ))^4=u^2 →
    80-77*((n:ℚ)/(d:ℚ))^4=3*v^2 →
    ((n:ℚ)/(d:ℚ))^2=1

theorem disk_iff_quartic_pair : DiskUniqueness01 ↔ QuarticPair43 := by
  constructor
  · intro disk n d u v hd he hu hv
    let x := (n:ℚ)/(d:ℚ)
    apply disk n d (3*x*u*v) hd he
    rw [equation_01,hu,hv]
    ring
  · intro pair n d y hd he hy
    have d0 : (d:ℚ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 from fun e => hd (by simp [e]))
    have n0 : (n:ℚ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 from fun e => hd (by
        have h : (d:ZMod 43)^2 = 0 := by simpa [e] using he.symm
        exact (pow_ne_zero 2 hd h).elim))
    rw [equation_01] at hy
    obtain ⟨u,v,hu,hv⟩ := rational_factors (div_ne_zero n0 d0) hy
    exact pair n d u v hd he hu hv

/-- The factor-square conditions admit a noncentral abscissa in the residue
class of 1 if the abscissa itself is allowed to be nonsquare. -/
theorem relaxed_counterexample43 :
    ∃ (a b : ℤ) (x u v : ℚ), (b : ZMod 43) ≠ 0 ∧ (a : ZMod 43)=(b : ZMod 43) ∧
      x=(a:ℚ)/(b:ℚ) ∧ 0 < x ∧ x ≠ 1 ∧ ¬ IsSquare x ∧
      21-20*x^2=u^2 ∧ 80-77*x^2=3*v^2 := by
  refine ⟨42304631753,41505022501,42304631753/41505022501,
    19554216779/41505022501,1617364873/41505022501,
    by decide,by decide,by norm_num,by norm_num,by norm_num,?_,by norm_num,by norm_num⟩
  intro sx
  obtain ⟨r,er⟩ := sx.exists_sq
  have si : IsSquare (((42304631753*41505022501):ℤ):ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨41505022501*r,?_⟩
    push_cast
    linear_combination (41505022501:ℚ)^2*er
  obtain ⟨w,ew⟩ := (Rat.isSquare_intCast_iff.mp si).exists_sq
  have test : ∀ w : ZMod 5, (((42304631753*41505022501):ℤ):ZMod 5) ≠ w^2 := by decide +kernel
  exact test w (by simpa using congrArg (Int.castRingHom (ZMod 5)) ew)

#print axioms relaxed_counterexample43
#print axioms rational_factors
#print axioms disk_iff_quartic_pair

end MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

