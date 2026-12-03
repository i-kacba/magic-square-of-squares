import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! Explicit incidences for the stage-two named layout proofs. -/
namespace ThreePrimeResidual.StageTwo
open Audit

theorem excluded_2315 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*010/011*") : False := by
  have E := D.edge L 0 0 1 0 4 1 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/*010/011*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 1 0 = (0:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/*010/011*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  have A := D.axis L (by
    refine ⟨?_,?_,?_⟩
    · rw [namedWord,
        show namedWeights "I2:0000/*010/011*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 1 0 = (0:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · rw [namedWord,
        show namedWeights "I2:0000/*010/011*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · rw [namedWord,
        show namedWeights "I2:0000/*010/011*" 0 3 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 1 3 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/011*" 2 3 = (0:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact first_quotient_axis_edge D.floor_q D.floor_r (D.lp L 2 false (by decide) (by decide)) (by simpa only [pow_one] using E) A

theorem excluded_2319 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*010/01*0") : False := by
  have E := D.edge L 0 0 1 0 4 1 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/*010/01*0" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/01*0" 1 0 = (0:ℤ) by decide,
        show namedWeights "I2:0000/*010/01*0" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/*010/01*0" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/01*0" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/01*0" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact first_quotient_corner_edge D.floor_p D.floor_q D.floor_r (D.lp L 2 false (by decide) (by decide)) (by simpa only [pow_one] using E)
    (D.corner L 1 false (by decide) (by decide))

theorem excluded_2321 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*010/010*") : False := by
  have E := D.edge L 0 0 1 0 4 1 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/*010/010*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 1 0 = (0:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/*010/010*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  have A := D.axis L (by
    refine ⟨?_,?_,?_⟩
    · rw [namedWord,
        show namedWeights "I2:0000/*010/010*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 1 0 = (0:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · rw [namedWord,
        show namedWeights "I2:0000/*010/010*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · rw [namedWord,
        show namedWeights "I2:0000/*010/010*" 0 3 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 1 3 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/*010/010*" 2 3 = (0:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact first_quotient_axis_edge D.floor_q D.floor_r (D.lp L 2 false (by decide) (by decide)) (by simpa only [pow_one] using E) A

end ThreePrimeResidual.StageTwo

