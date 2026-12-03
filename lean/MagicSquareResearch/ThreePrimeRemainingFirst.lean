import MagicSquareResearch.ThreePrimeRemainingFirstBounds
import MagicSquareResearch.ThreePrimeRemainingFirstArithmetic

/-! Physical exclusions for the seventeen outstanding first-stage catalogue rows. -/
namespace ThreePrimeResidual.RemainingFirst

open Audit AuditStageOne StageTwo

private def firstLinear : EdgePlan := ⟨0, 3, 0, 2, 1, 0, true, true, false, false⟩
private def firstCubic : EdgePlan := ⟨1, 0, 0, 2, 3, 0, false, true, false, true⟩
private def linearWithSquare : EdgePlan := ⟨0, 3, 0, 0, 1, 2, true, false, false, false⟩
private def cubicWithSquare : EdgePlan := ⟨1, 0, 0, 0, 3, 2, false, false, false, true⟩
private def cubicMiddleAtRight : EdgePlan := ⟨1, 0, 0, 1, 3, 1, false, false, false, true⟩
private def cubicMiddleAtLeft : EdgePlan := ⟨1, 0, 1, 0, 3, 1, false, false, false, true⟩
private def linearMiddleAtRight : EdgePlan := ⟨0, 3, 0, 1, 1, 1, true, false, false, false⟩
private def linearMiddleAtLeft : EdgePlan := ⟨0, 3, 0, 1, 1, 1, true, true, false, false⟩
private def middleLinear : EdgePlan := ⟨0, 4, 0, 1, 0, 1, true, true, false, false⟩

private theorem weaken_p_edge (D : PrimeWords) {s : ℤ}
    (h : s^4 < 2*(D.p:ℤ)) : s^4 < 2*(D.p:ℤ)^3 := by
  have P := D.floor_p
  have H := pow_le_pow_right₀ (by linarith : 1≤(D.p:ℤ)) (by decide : (1:ℕ)≤3)
  exact h.trans_le (by simpa using mul_le_mul_of_nonneg_left H (by decide : (0:ℤ)≤2))

private theorem excluded_212 (D : PrimeWords) (L : D.LayoutAt "I0:0000/00*1/001*") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Opp := opposite_from_first_corner D (by simpa [block, restNorm] using Cp)
  have Eq := firstLinear.atMiddle D (switched := "I0:0000/001*/00*1") (by decide) (by decide) L
  have Er := firstLinear.atLast D (by decide) L
  exact two_edges_opposite D.floor_p D.floor_q D.floor_r Opp
    (weaken_p_edge D (by simpa [firstLinear] using Eq))
    (weaken_p_edge D (by simpa [firstLinear] using Er))

/-- The oriented last edge leaves a linear factor in each complementary prime.
The selected replay inequality is therefore r⁴ < 2 p q. -/
private theorem excluded_220 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0*10/00*1") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Opp := opposite_from_first_corner D (by simpa [block, restNorm] using Cp)
  have Cq := D.corner L 1 true (by decide) (by decide)
  have Er := linearMiddleAtRight.atLast D (by decide) L
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq) (by simpa [linearMiddleAtRight] using Er)

private theorem excluded_224 (D : PrimeWords) (L : D.LayoutAt "I0:0000/00*1/010*") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Eq := linearWithSquare.atMiddle D (switched := "I0:0000/010*/00*1") (by decide) (by decide) L
  have Er := cubicWithSquare.atLast D (by decide) L
  exact two_edges_first_corner D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [linearWithSquare] using Eq) (by simpa [cubicWithSquare] using Er)

private theorem excluded_226 (D : PrimeWords) (L : D.LayoutAt "I0:0000/00*1/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Eq := linearWithSquare.atMiddle D (switched := "I0:0000/01*0/00*1") (by decide) (by decide) L
  have Er := cubicWithSquare.atLast D (by decide) L
  exact two_edges_first_corner D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [linearWithSquare] using Eq) (by simpa [cubicWithSquare] using Er)

private theorem excluded_228 (D : PrimeWords) (L : D.LayoutAt "I0:0000/00*1/01*1") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Eq := linearWithSquare.atMiddle D (switched := "I0:0000/01*1/00*1") (by decide) (by decide) L
  have Er := cubicWithSquare.atLast D (by decide) L
  exact two_edges_first_corner D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [linearWithSquare] using Eq) (by simpa [cubicWithSquare] using Er)

private theorem excluded_230 (D : PrimeWords) (L : D.LayoutAt "I0:0000/00*1/011*") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Eq := linearWithSquare.atMiddle D (switched := "I0:0000/011*/00*1") (by decide) (by decide) L
  have Er := cubicWithSquare.atLast D (by decide) L
  exact two_edges_first_corner D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [linearWithSquare] using Eq) (by simpa [cubicWithSquare] using Er)

private theorem excluded_238 (D : PrimeWords) (L : D.LayoutAt "I0:0000/*010/00*1") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Opp := opposite_from_first_corner D (by simpa [block, restNorm] using Cp)
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Er := linearMiddleAtLeft.atLast D (by decide) L
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq) (by simpa [linearMiddleAtLeft] using Er)

private theorem excluded_240 (D : PrimeWords) (L : D.LayoutAt "I0:0000/*011/00*1") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Opp := opposite_from_first_corner D (by simpa [block, restNorm] using Cp)
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Er := linearMiddleAtLeft.atLast D (by decide) L
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq) (by simpa [linearMiddleAtLeft] using Er)

private theorem excluded_470 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0*10/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Cq := D.corner L 1 true (by decide) (by decide)
  have Er := cubicMiddleAtRight.atLast D (by decide) L
  exact two_corners_last_edge D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [block, restNorm] using Cq)
    (by simpa [cubicMiddleAtRight] using Er)

private theorem excluded_472 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0*01/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Cq := D.corner L 1 true (by decide) (by decide)
  have Er := cubicMiddleAtRight.atLast D (by decide) L
  exact two_corners_last_edge D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [block, restNorm] using Cq)
    (by simpa [cubicMiddleAtRight] using Er)

private theorem excluded_716 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0*11/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Cq := D.corner L 1 true (by decide) (by decide)
  have Er := cubicMiddleAtRight.atLast D (by decide) L
  exact two_corners_last_edge D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [block, restNorm] using Cq)
    (by simpa [cubicMiddleAtRight] using Er)

private theorem excluded_804 (D : PrimeWords) (L : D.LayoutAt "I0:0000/01*0/01*1") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Opp := opposite_from_first_corner D (by simpa [block, restNorm] using Cp)
  have Eq := firstCubic.atMiddle D (switched := "I0:0000/01*1/01*0") (by decide) (by decide) L
  have Er := firstCubic.atLast D (by decide) L
  exact two_edges_opposite D.floor_p D.floor_q D.floor_r Opp
    (by simpa [firstCubic] using Eq) (by simpa [firstCubic] using Er)

private theorem excluded_808 (D : PrimeWords) (L : D.LayoutAt "I0:0000/*010/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Er := cubicMiddleAtLeft.atLast D (by decide) L
  exact two_corners_last_edge D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [block, restNorm] using Cq)
    (by simpa [cubicMiddleAtLeft] using Er)

private theorem excluded_812 (D : PrimeWords) (L : D.LayoutAt "I0:0000/*001/01*0") : False := by
  have Cp := D.corner L 0 false (by decide) (by decide)
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Er := cubicMiddleAtLeft.atLast D (by decide) L
  exact two_corners_last_edge D.floor_p D.floor_q D.floor_r
    (by simpa [block, restNorm] using Cp) (by simpa [block, restNorm] using Cq)
    (by simpa [cubicMiddleAtLeft] using Er)

private theorem excluded_1901 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*010/00*1") : False := by
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Opp := opposite_from_first_edge D (switched := "I2:0000/00*1/*010") (by decide) L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have Er := middleLinear.atLast D (by decide) L
  have P := D.floor_p
  have Q := D.floor_q
  have edge : (D.r:ℤ)^4 < 2*(D.q:ℤ) := by simpa [middleLinear] using Er
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq)
    (edge.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private theorem excluded_1903 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*011/00*1") : False := by
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Opp := opposite_from_first_edge D (switched := "I2:0000/00*1/*011") (by decide) L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have Er := middleLinear.atLast D (by decide) L
  have P := D.floor_p
  have Q := D.floor_q
  have edge : (D.r:ℤ)^4 < 2*(D.q:ℤ) := by simpa [middleLinear] using Er
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq)
    (edge.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private theorem excluded_1979 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*001/001*") : False := by
  have Cq := D.corner L 1 false (by decide) (by decide)
  have Opp := opposite_from_first_edge D (switched := "I2:0000/001*/*001") (by decide) L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have Er := middleLinear.atLast D (by decide) L
  have P := D.floor_p
  have Q := D.floor_q
  have edge : (D.r:ℤ)^4 < 2*(D.q:ℤ) := by simpa [middleLinear] using Er
  exact opposite_middle_corner_last_edge D.floor_p D.floor_q D.floor_r Opp
    (by simpa [block, restNorm] using Cq)
    (edge.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
def remainingFirst : List (ℕ × String) := [
  (212, "I0:0000/00*1/001*"),
  (220, "I0:0000/0*10/00*1"),
  (224, "I0:0000/00*1/010*"),
  (226, "I0:0000/00*1/01*0"),
  (228, "I0:0000/00*1/01*1"),
  (230, "I0:0000/00*1/011*"),
  (238, "I0:0000/*010/00*1"),
  (240, "I0:0000/*011/00*1"),
  (470, "I0:0000/0*10/01*0"),
  (472, "I0:0000/0*01/01*0"),
  (716, "I0:0000/0*11/01*0"),
  (804, "I0:0000/01*0/01*1"),
  (808, "I0:0000/*010/01*0"),
  (812, "I0:0000/*001/01*0"),
  (1901, "I2:0000/*010/00*1"),
  (1903, "I2:0000/*011/00*1"),
  (1979, "I2:0000/*001/001*")]

def remainingFirstKeys : List ℕ := remainingFirst.map Prod.fst

theorem remaining_first_count : remainingFirstKeys.length = 17 ∧ remainingFirstKeys.Nodup ∧
    remainingFirst.all catalogue.contains = true := by decide +kernel

theorem no_layout {key : ℕ} {name : String} (row : (key,name) ∈ remainingFirst)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [remainingFirst,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded_212 D L
  · exact excluded_220 D L
  · exact excluded_224 D L
  · exact excluded_226 D L
  · exact excluded_228 D L
  · exact excluded_230 D L
  · exact excluded_238 D L
  · exact excluded_240 D L
  · exact excluded_470 D L
  · exact excluded_472 D L
  · exact excluded_716 D L
  · exact excluded_804 D L
  · exact excluded_808 D L
  · exact excluded_812 D L
  · exact excluded_1901 D L
  · exact excluded_1903 D L
  · exact excluded_1979 D L

theorem excluded_of_key {key : ℕ} {name : String} (listed : (key,name) ∈ catalogue)
    (selected : key ∈ remainingFirstKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp remaining_first_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

#print axioms remaining_first_count
#print axioms no_layout
#print axioms excluded_of_key

end ThreePrimeResidual.RemainingFirst

