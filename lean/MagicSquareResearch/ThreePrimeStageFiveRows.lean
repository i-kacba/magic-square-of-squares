import MagicSquareResearch.ThreePrimeStageFiveComparison
import MagicSquareResearch.ThreePrimeStageTwoInputs

/-! The stage-five comparisons on the actual named words. -/
namespace ThreePrimeResidual.StageFive

open Audit AuditStageOne Physical StageTwo

local macro "word_at " name:str "," j:term "," a:term "," b:term "," c:term : tactic =>
  `(tactic|
    · rw [namedWord,
        show namedWeights $name 0 $j = ($a : ℤ) by decide,
        show namedWeights $name 1 $j = ($b : ℤ) by decide,
        show namedWeights $name 2 $j = ($c : ℤ) by decide]
      norm_num [factor, Int.toNat, star_mul, star_pow, common, StageTwo.side] <;> ring)

theorem excluded_347 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0011/01*0") : False := by
  let W := namedWord "I0:0000/0011/01*0" D.a D.b D.c
  have P : (D.p:ℤ)^2 < D.r :=
    coupled_level_two (W:=W) (A:=star D.b) (β:=D.a) (C:=D.c)
      D.hq D.hp D.hr D.pq D.pr D.po D.ro
      ((normZ_star _).trans D.nb) D.na D.nc L
      1 ![false,true,true] 2 1 0 (by decide) (by decide) (by decide) 4 6 2 true false
      (by
        change (star (namedWord "I0:0000/0011/01*0" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0011/01*0", 3, (-2), 1, (-1))
      (by
        change (star (namedWord "I0:0000/0011/01*0" D.a D.b D.c 2))^2 = _
        word_at "I0:0000/0011/01*0", 2, (-2), 1, 0)
      (by
        refine ⟨(star D.a)^2*(star D.b)^2*(star D.c)^2,?_⟩
        change namedWord "I0:0000/0011/01*0" D.a D.b D.c 0 = _
        word_at "I0:0000/0011/01*0", 0, (-1), (-1), (-1))
      (by decide) (by decide)
  have H := ContentCensus.named_exponent_bound D.hp D.hq D.hr D.pq D.pr D.qr
    D.po D.qo D.ro D.na D.nb D.nc L 0 ![false,true,true] false true false 0 2 1
    (by decide) (by decide) (by decide)
  have E := D.edge L 1 0 0 0 3 2 false false (by decide) (by decide) (by
    constructor
    · left
      word_at "I0:0000/0011/01*0", 0, (-1), (-1), (-1)
    · right
      word_at "I0:0000/0011/01*0", 1, (-2), (-1), 1)
  have p := D.floor_p
  have pp := positive_prime D.hp
  have qp := positive_prime D.hq
  have rp := positive_prime D.hr
  norm_num [K] at H
  have Q : (D.q:ℤ)^2 < 2*(D.p:ℤ)^4 := by
    apply lt_of_mul_lt_mul_left (a:=(D.q:ℤ)^2*(D.r:ℤ)^2) _ (by positivity)
    nlinarith only [H]
  have P' := pow_lt_pow_left₀ P (sq_nonneg _) (by decide : (4:ℕ)≠0)
  have Q' := mul_lt_mul_of_pos_left Q (show 0<2*(D.p:ℤ)^3 by positivity)
  have C : (D.p:ℤ) < 4 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^7) _ (by positivity)
    nlinarith only [P',Q',E]
  omega

theorem excluded_2070 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0110/*000") : False := by
  let W := namedWord "I2:0000/0110/*000" D.a D.b D.c
  have P : (D.p:ℤ) < D.r :=
    coupled_level_two (W:=W) (A:=star D.b) (β:=star D.a) (C:=D.c)
      D.hq D.hp D.hr D.pq D.pr D.po D.ro
      ((normZ_star _).trans D.nb) ((normZ_star _).trans D.na) D.nc L
      1 ![false,true,false] 0 2 1 (by decide) (by decide) (by decide) 4 6 2 false true
      (by
        change (namedWord "I2:0000/0110/*000" D.a D.b D.c 0)^2 = _
        word_at "I2:0000/0110/*000", 0, (-2), (-1), 0)
      (by
        change (namedWord "I2:0000/0110/*000" D.a D.b D.c 3)^2 = _
        word_at "I2:0000/0110/*000", 3, (-2), (-1), (-1))
      (by
        refine ⟨D.a^2*(star D.b)^2*D.c^2,?_⟩
        change star (namedWord "I2:0000/0110/*000" D.a D.b D.c 2) = _
        word_at "I2:0000/0110/*000", 2, (-1), 1, (-1))
      (by decide) (by decide)
  have R : (D.r:ℤ)^2 < D.p :=
    coupled_level_two (W:=W) (A:=star D.b) (β:=D.c) (C:=D.a)
      D.hq D.hr D.hp D.qr.symm D.pr.symm D.ro D.po
      ((normZ_star _).trans D.nb) D.nc D.na L
      3 ![false,true,true] 1 2 0 (by decide) (by decide) (by decide) 4 2 6 true false
      (by
        change (star (namedWord "I2:0000/0110/*000" D.a D.b D.c 1))^2 = _
        word_at "I2:0000/0110/*000", 1, (-2), 1, (-1))
      (by
        change (star (namedWord "I2:0000/0110/*000" D.a D.b D.c 2))^2 = _
        word_at "I2:0000/0110/*000", 2, (-1), 1, (-1))
      (by
        refine ⟨(star D.a)^4*(star D.b)^2,?_⟩
        change namedWord "I2:0000/0110/*000" D.a D.b D.c 0 = _
        word_at "I2:0000/0110/*000", 0, (-2), (-1), 0)
      (by decide) (by decide)
  have r := D.floor_r
  have G : (D.r:ℤ) ≤ (D.r:ℤ)^2 := by
    simpa [pow_two] using (le_mul_of_one_le_right (show (0:ℤ) ≤ D.r by omega)
      (show (1:ℤ) ≤ D.r by omega))
  omega

theorem excluded_2151 (D : PrimeWords) (L : D.LayoutAt "I2:0000/*001/011*") : False := by
  let W := namedWord "I2:0000/*001/011*" D.a D.b D.c
  have Q : (D.q:ℤ)^2 < D.p :=
    coupled_level_two (W:=W) (A:=star D.c) (β:=D.b) (C:=D.a)
      D.hr D.hq D.hp D.qr D.pq.symm D.qo D.po
      ((normZ_star _).trans D.nc) D.nb D.na L
      3 ![false,true,true] 1 2 0 (by decide) (by decide) (by decide) 4 2 6 true false
      (by
        change (star (namedWord "I2:0000/*001/011*" D.a D.b D.c 1))^2 = _
        word_at "I2:0000/*001/011*", 1, (-2), (-1), 1)
      (by
        change (star (namedWord "I2:0000/*001/011*" D.a D.b D.c 2))^2 = _
        word_at "I2:0000/*001/011*", 2, (-1), (-1), 1)
      (by
        refine ⟨(star D.a)^4*(star D.c)^2,?_⟩
        change namedWord "I2:0000/*001/011*" D.a D.b D.c 0 = _
        word_at "I2:0000/*001/011*", 0, (-2), 0, (-1))
      (by decide) (by decide)
  have H := ContentCensus.named_exponent_bound D.hp D.hq D.hr D.pq D.pr D.qr
    D.po D.qo D.ro D.na D.nb D.nc L 0 ![false,false,false] true false false 3 0 1
    (by decide) (by decide) (by decide)
  have p := D.floor_p
  have pp := positive_prime D.hp
  have rp := positive_prime D.hr
  norm_num [K] at H
  have P : (D.p:ℤ)^2 < 2*(D.q:ℤ)^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^4*(D.r:ℤ)^2) _ (by positivity)
    nlinarith only [H]
  have B : (D.p:ℤ) < 2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)) _ (by positivity)
    nlinarith only [P,Q]
  omega

private def efeName (twin : Bool) :=
  if twin then "I2:0000/0101/010*" else "I2:0000/0101/000*"

/-- The two rows differ by one sign in column 1. It reverses the side of
the comparison generator in the first deletion. -/
private theorem efe_skew_forward (D : PrimeWords) (t : Bool) (L : D.LayoutAt (efeName t)) :
    (D.p:ℤ) < D.r := by
  let W := namedWord (efeName t) D.a D.b D.c
  exact coupled_level_two (W:=W) (A:=D.b) (β:=star D.a) (C:=StageTwo.side D.c t)
    D.hq D.hp D.hr D.pq D.pr D.po D.ro D.nb ((normZ_star _).trans D.na)
    ((StageTwo.side_norm _ _).trans D.nc) L
    0 ![false,true,false] 0 2 1 (by decide) (by decide) (by decide) 4 6 2 true true
    (by
      change (namedWord (efeName t) D.a D.b D.c 1)^2 = _
      cases t <;> simp only [efeName,StageTwo.side,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 1, (-2), 1, (-1)
      · word_at "I2:0000/0101/010*", 1, (-2), 1, 1)
    (by
      change (namedWord (efeName t) D.a D.b D.c 3)^2 = _
      cases t <;> simp only [efeName,StageTwo.side,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 3, (-2), 1, 0
      · word_at "I2:0000/0101/010*", 3, (-2), 1, 0)
    (by
      refine ⟨D.a^2*D.b^2*D.c^2,?_⟩
      change star (namedWord (efeName t) D.a D.b D.c 2) = _
      cases t <;> simp only [efeName,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 2, (-1), (-1), (-1)
      · word_at "I2:0000/0101/010*", 2, (-1), (-1), (-1))
    (by decide) (by decide)

private theorem efe_skew_backward (D : PrimeWords) (t : Bool) (L : D.LayoutAt (efeName t)) :
    (D.r:ℤ) < D.p := by
  let W := namedWord (efeName t) D.a D.b D.c
  exact coupled_level_two (W:=W) (A:=star D.b) (β:=star D.c) (C:=star D.a)
    D.hq D.hr D.hp D.qr.symm D.pr.symm D.ro D.po
    ((normZ_star _).trans D.nb) ((normZ_star _).trans D.nc) ((normZ_star _).trans D.na) L
    1 ![false,false,true] 0 1 2 (by decide) (by decide) (by decide) 4 2 6 true true
    (by
      change (namedWord (efeName t) D.a D.b D.c 0)^2 = _
      cases t <;> simp only [efeName,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 0, (-2), (-1), (-1)
      · word_at "I2:0000/0101/010*", 0, (-2), (-1), (-1))
    (by
      change (namedWord (efeName t) D.a D.b D.c 2)^2 = _
      cases t <;> simp only [efeName,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 2, (-1), (-1), (-1)
      · word_at "I2:0000/0101/010*", 2, (-1), (-1), (-1))
    (by
      refine ⟨D.a^4*(star D.b)^2,?_⟩
      change star (namedWord (efeName t) D.a D.b D.c 3) = _
      cases t <;> simp only [efeName,if_false,if_true,Bool.false_eq_true]
      · word_at "I2:0000/0101/000*", 3, (-2), 1, 0
      · word_at "I2:0000/0101/010*", 3, (-2), 1, 0)
    (by decide) (by decide)

theorem excluded_1742 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0101/000*") : False :=
  (efe_skew_forward D false L).asymm (efe_skew_backward D false L)

theorem excluded_2480 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0101/010*") : False :=
  (efe_skew_forward D true L).asymm (efe_skew_backward D true L)

end ThreePrimeResidual.StageFive
