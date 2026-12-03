import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! Explicit incidences for the stage-two named layout proofs. -/
namespace ThreePrimeResidual.StageTwo
open Audit

theorem excluded_101 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0010/01*0") : False := by
  have E := D.edge L 1 0 0 0 3 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0010/01*0" 0 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0010/01*0" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0010/01*0" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I0:0000/0010/01*0" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I0:0000/0010/01*0" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0010/01*0" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 3 2 (by decide) (D.lq L 2 false (by decide)) E

theorem excluded_103 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/01*0") : False := by
  have E := D.edge L 1 0 0 0 3 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0001/01*0" 0 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*0" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*0" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I0:0000/0001/01*0" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*0" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*0" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 3 2 (by decide) (D.lq L 3 false (by decide)) E

theorem excluded_105 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/01*1") : False := by
  have E := D.edge L 1 0 0 0 3 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0001/01*1" 0 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*1" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*1" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I0:0000/0001/01*1" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*1" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0001/01*1" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 3 2 (by decide) (D.lq L 3 false (by decide)) E

theorem excluded_223 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0100/00*1") : False := by
  have E := D.edge L 0 3 0 0 1 2 true false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0100/00*1" 0 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0100/00*1" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0100/00*1" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0100/00*1" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I0:0000/0100/00*1" 1 1 = (1:ℤ) by decide,
        show namedWeights "I0:0000/0100/00*1" 2 1 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_once D.floor_p D.floor_q D.floor_r 1 (by decide) (D.lq L 1 false (by decide)) E

theorem excluded_1782 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0001/010*") : False := by
  have E := D.edge L 0 0 0 0 4 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0001/010*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0001/010*" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0001/010*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/0001/010*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0001/010*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0001/010*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 4 2 (by decide) (D.lq L 3 false (by decide)) E

theorem excluded_1784 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0001/01*0") : False := by
  have E := D.edge L 0 0 0 0 4 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0001/01*0" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0001/01*0" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0001/01*0" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/0001/01*0" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0001/01*0" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0001/01*0" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 4 2 (by decide) (D.lq L 3 false (by decide)) E

theorem excluded_1904 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/00*1") : False := by
  have E := D.edge L 0 4 0 0 0 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/00*1" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/00*1" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0100/00*1" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/00*1" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/00*1" 1 1 = (1:ℤ) by decide,
        show namedWeights "I2:0000/0100/00*1" 2 1 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_once D.floor_p D.floor_q D.floor_r 0 (by decide) (D.lq L 1 false (by decide)) E

theorem excluded_1986 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/001*") : False := by
  have E := D.edge L 0 4 0 0 0 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/001*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/001*" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0100/001*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/001*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/001*" 1 1 = (1:ℤ) by decide,
        show namedWeights "I2:0000/0100/001*" 2 1 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_once D.floor_p D.floor_q D.floor_r 0 (by decide) (D.lq L 1 false (by decide)) E

theorem excluded_2442 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/01*1") : False := by
  have E := D.edge L 0 0 0 2 4 0 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/01*1" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/01*1" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0100/01*1" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/0100/01*1" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/01*1" 1 1 = (1:ℤ) by decide,
        show namedWeights "I2:0000/0100/01*1" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 4 0 (by decide) (D.lq L 1 false (by decide)) E

theorem excluded_2444 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/011*") : False := by
  have E := D.edge L 0 0 0 2 4 0 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0100/011*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/011*" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0100/011*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/0100/011*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0100/011*" 1 1 = (1:ℤ) by decide,
        show namedWeights "I2:0000/0100/011*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  exact quotient_edge_pow D.floor_p D.floor_q D.floor_r 4 0 (by decide) (D.lq L 1 false (by decide)) E

end ThreePrimeResidual.StageTwo

