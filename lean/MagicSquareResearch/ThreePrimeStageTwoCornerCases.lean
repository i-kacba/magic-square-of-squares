import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! Explicit incidences for the stage-two named layout proofs. -/
namespace ThreePrimeResidual.StageTwo
open Audit

theorem excluded_88 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/0010") : False := by
  exact two_quotients D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.lr L 2 false (by decide))

theorem excluded_97 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/0*10") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.corner L 2 true (by decide) (by decide))

theorem excluded_99 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/0*11") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.corner L 2 true (by decide) (by decide))

theorem excluded_100 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/0100") : False := by
  exact two_quotients D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.lr L 1 false (by decide))

theorem excluded_115 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/*010") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_117 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0001/*011") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_469 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0100/0*01") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 1 false (by decide)) (D.corner L 2 true (by decide) (by decide))

theorem excluded_767 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0100/*001") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 1 false (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_1781 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0001/0100") : False := by
  exact two_quotients D.floor_p D.floor_q D.floor_r (D.lq L 3 false (by decide)) (D.lr L 1 false (by decide))

theorem excluded_2150 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0111/*001") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 0 true (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_2158 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/*001") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 1 false (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_2322 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/*010") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 1 false (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_2396 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0111/*011") : False := by
  exact quotient_corner D.floor_p D.floor_q D.floor_r (D.lq L 0 true (by decide)) (D.corner L 2 false (by decide) (by decide))

theorem excluded_2445 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0100/0111") : False := by
  exact two_quotients D.floor_p D.floor_q D.floor_r (D.lq L 1 false (by decide)) (D.lr L 0 true (by decide))

end ThreePrimeResidual.StageTwo

