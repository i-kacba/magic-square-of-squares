import MagicSquareResearch.ThreePrimeStageSixAxis

/-! The two coupled exceptional divisors in each remaining signed layout. -/
namespace ThreePrimeResidual.StageSix
open StageFive StageTwo Audit Physical
local macro "word_at " name:str "," j:term "," a:term "," b:term "," c:term : tactic =>
  `(tactic|
    · rw [namedWord,
        show namedWeights $name 0 $j = ($a : ℤ) by decide,
        show namedWeights $name 1 $j = ($b : ℤ) by decide,
        show namedWeights $name 2 $j = ($c : ℤ) by decide]
      norm_num [factor, Int.toNat, star_mul, star_pow, common, StageTwo.side] <;> ring)

theorem excluded_339 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0011/0*01") : False := by
  let W := namedWord "I0:0000/0011/0*01" D.a D.b D.c
  have P : (D.p:ℤ)^4 < 2*(D.r:ℤ)^2 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=D.a) (C:=D.c)
      D.hq D.hp D.hr D.pq D.pr D.po D.ro
      ((normZ_star _).trans D.nb) D.na D.nc L
      1 ![false,true,true] 1 2 0 (by decide) (by decide) (by decide) 4 6 0 2 (by decide)
      (by
        change (star (namedWord "I0:0000/0011/0*01" D.a D.b D.c 2))^2 = _
        word_at "I0:0000/0011/0*01", 2, (-2), (1), (-1))
      (by
        change (star (namedWord "I0:0000/0011/0*01" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0011/0*01", 3, (-2), (1), (1))
      (by
        refine ⟨(star D.a)^2*(star D.b)^2*(star D.c)^2,?_⟩
        change namedWord "I0:0000/0011/0*01" D.a D.b D.c 0 = _
        word_at "I0:0000/0011/0*01", 0, (-1), (-1), (-1))
      (by decide) (by decide)
  have R : (D.r:ℤ)^4 < 2*(D.p:ℤ)^3 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=star D.c) (C:=D.a)
      D.hq D.hr D.hp D.qr.symm D.pr.symm D.ro D.po
      ((normZ_star _).trans D.nb) ((normZ_star _).trans D.nc) D.na L
      2 ![false,false,true] 2 0 1 (by decide) (by decide) (by decide) 4 2 2 3 (by decide)
      (by
        change (star (namedWord "I0:0000/0011/0*01" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0011/0*01", 3, (-2), (1), (1))
      (by
        change (namedWord "I0:0000/0011/0*01" D.a D.b D.c 0)^2 = _
        word_at "I0:0000/0011/0*01", 0, (-1), (-1), (-1))
      (by
        refine ⟨(star D.a)^4*(star D.b)^2,?_⟩
        change namedWord "I0:0000/0011/0*01" D.a D.b D.c 1 = _
        word_at "I0:0000/0011/0*01", 1, (-2), (-1), (0))
      (by decide) (by decide)
  have pos : (1:ℤ) ≤ D.p := by have := D.floor_p; omega
  have up : (D.p:ℤ)^3 ≤ (D.p:ℤ)^4 := by
    simpa [pow_succ] using (le_mul_of_one_le_right (pow_nonneg (by omega : (0:ℤ)≤D.p) 3) pos)
  exact incompatible D.floor_p (positive_prime D.hr) P (by linarith)

theorem excluded_357 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0011/*001") : False := by
  let W := namedWord "I0:0000/0011/*001" D.a D.b D.c
  have P : (D.p:ℤ)^4 < 2*(D.r:ℤ)^2 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=D.a) (C:=D.c)
      D.hq D.hp D.hr D.pq D.pr D.po D.ro
      ((normZ_star _).trans D.nb) D.na D.nc L
      1 ![false,true,true] 1 2 0 (by decide) (by decide) (by decide) 4 6 0 2 (by decide)
      (by
        change (star (namedWord "I0:0000/0011/*001" D.a D.b D.c 2))^2 = _
        word_at "I0:0000/0011/*001", 2, (-2), (1), (-1))
      (by
        change (star (namedWord "I0:0000/0011/*001" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0011/*001", 3, (-2), (1), (1))
      (by
        refine ⟨(star D.a)^2*(star D.b)^2*(D.c)^1*(star D.c)^1,?_⟩
        change namedWord "I0:0000/0011/*001" D.a D.b D.c 0 = _
        word_at "I0:0000/0011/*001", 0, (-1), (-1), (0))
      (by decide) (by decide)
  have R : (D.r:ℤ)^4 < 2*(D.p:ℤ)^4 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=star D.c) (C:=D.a)
      D.hq D.hr D.hp D.qr.symm D.pr.symm D.ro D.po
      ((normZ_star _).trans D.nb) ((normZ_star _).trans D.nc) D.na L
      2 ![false,false,true] 2 1 0 (by decide) (by decide) (by decide) 4 2 0 4 (by decide)
      (by
        change (star (namedWord "I0:0000/0011/*001" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0011/*001", 3, (-2), (1), (1))
      (by
        change (namedWord "I0:0000/0011/*001" D.a D.b D.c 1)^2 = _
        word_at "I0:0000/0011/*001", 1, (-2), (-1), (-1))
      (by
        refine ⟨(D.a)^1*(star D.a)^3*(star D.b)^2,?_⟩
        change namedWord "I0:0000/0011/*001" D.a D.b D.c 0 = _
        word_at "I0:0000/0011/*001", 0, (-1), (-1), (0))
      (by decide) (by decide)
  exact incompatible D.floor_p (positive_prime D.hr) P R.le

theorem excluded_855 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0101/*011") : False := by
  let W := namedWord "I0:0000/0101/*011" D.a D.b D.c
  have P : (D.p:ℤ)^4 < 2*(D.r:ℤ)^2 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=D.a) (C:=D.c)
      D.hq D.hp D.hr D.pq D.pr D.po D.ro
      ((normZ_star _).trans D.nb) D.na D.nc L
      2 ![false,true,true] 1 2 0 (by decide) (by decide) (by decide) 4 6 0 2 (by decide)
      (by
        change (star (namedWord "I0:0000/0101/*011" D.a D.b D.c 1))^2 = _
        word_at "I0:0000/0101/*011", 1, (-2), (1), (-1))
      (by
        change (star (namedWord "I0:0000/0101/*011" D.a D.b D.c 3))^2 = _
        word_at "I0:0000/0101/*011", 3, (-2), (1), (1))
      (by
        refine ⟨(star D.a)^2*(star D.b)^2*(D.c)^1*(star D.c)^1,?_⟩
        change namedWord "I0:0000/0101/*011" D.a D.b D.c 0 = _
        word_at "I0:0000/0101/*011", 0, (-1), (-1), (0))
      (by decide) (by decide)
  have R : (D.r:ℤ)^4 < 2*(D.p:ℤ)^4 :=
    sharp_axis (W:=W) (A:=star D.b) (β:=D.c) (C:=D.a)
      D.hq D.hr D.hp D.qr.symm D.pr.symm D.ro D.po
      ((normZ_star _).trans D.nb) D.nc D.na L
      3 ![false,true,false] 1 2 0 (by decide) (by decide) (by decide) 4 2 0 4 (by decide)
      (by
        change (star (namedWord "I0:0000/0101/*011" D.a D.b D.c 1))^2 = _
        word_at "I0:0000/0101/*011", 1, (-2), (1), (-1))
      (by
        change (namedWord "I0:0000/0101/*011" D.a D.b D.c 2)^2 = _
        word_at "I0:0000/0101/*011", 2, (-2), (-1), (1))
      (by
        refine ⟨(D.a)^1*(star D.a)^3*(star D.b)^2,?_⟩
        change namedWord "I0:0000/0101/*011" D.a D.b D.c 0 = _
        word_at "I0:0000/0101/*011", 0, (-1), (-1), (0))
      (by decide) (by decide)
  exact incompatible D.floor_p (positive_prime D.hr) P R.le

#print axioms excluded_339
#print axioms excluded_357
#print axioms excluded_855
end ThreePrimeResidual.StageSix
