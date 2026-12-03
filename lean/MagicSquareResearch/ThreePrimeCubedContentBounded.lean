import MagicSquareResearch.ThreePrimeCubedContentCertificate
import MagicSquareResearch.ThreePrimeStageSixAxis

/-! Two closed height reductions, including a profile with two lower stars. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo StageFive Physical MagicSquareCenter
open Physical.Binary.ThreeBlock

private theorem floor_case {p : ℕ} (H : p.Prime) (mod4 : p%4=1) (bound : p<10) :
    p=5 := by
  have P := H.two_le
  have choice : p=5 ∨ p=9 := by omega
  rcases choice with eq|rfl
  · exact eq
  · norm_num at H

local macro "unpack_word" : tactic =>
  `(tactic| (norm_num [oriented,ContentCensus.conjugate,words,fullWord,block,generators,
     exponents,profile,retained,common,StageTwo.side,star_mul,star_pow,
     Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring))

/-- The two-star profile 0020/0120/0221 violates the prime height bounds. -/
theorem excluded_0020_0120_0221 (D : PrimeWords)
    (L : HasLayout D (profile 20 120 221)) (nz : HasNonzero D (profile 20 120 221)) : False := by
  let I := profile 20 120 221
  let W := words D I
  have C₁ := exponent_bound D (I:=I) (by decide) L nz
    0 ![false,false,false] true false false 4 0 1 (by decide) (by decide) (by decide)
  have C₂ := exponent_bound D (I:=I) (by decide) L nz
    3 ![true,false,false] false false false 0 1 2 (by decide) (by decide) (by decide)
  have P : 0 < (D.p:ℤ) := positive_prime D.hp
  have Q : 0 < (D.q:ℤ) := positive_prime D.hq
  have R : 0 < (D.r:ℤ) := positive_prime D.hr
  have A : (D.p:ℤ)^2 < 2*D.q^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^6*D.r^2) _ (by positivity)
    norm_num [K] at C₁
    nlinarith only [C₁]
  have B : (D.r:ℤ)^2 < 3*D.p^6 := by
    apply lt_of_mul_lt_mul_left (a:=(D.q:ℤ)^2*D.r^2) _ (by positivity)
    norm_num [K] at C₂
    nlinarith only [C₂]
  have C : (D.q:ℤ)^4 < 2*(D.r:ℤ)^1 :=
    StageSix.sharp_axis (W:=W) (A:=star D.a) (β:=star D.b) (C:=star D.c)
      D.hp D.hq D.hr D.pq.symm D.qr D.qo D.ro
      ((normZ_star _).trans D.na) ((normZ_star _).trans D.nb) ((normZ_star _).trans D.nc) L
      2 ![false,false,false] 0 2 1 (by decide) (by decide) (by decide) 12 2 2 1 (by decide)
      (by dsimp only [W,I]; unpack_word)
      (by dsimp only [W,I]; unpack_word)
      (by refine ⟨(star D.a)^6*D.c^2,?_⟩; dsimp only [W,I]; unpack_word)
      (by decide) (by decide)
  simp only [pow_one] at C
  have A₃ := pow_lt_pow_left₀ A (by positivity) (by decide : (3:ℕ)≠0)
  have C₂' := pow_lt_pow_left₀ C (by positivity) (by decide : (2:ℕ)≠0)
  have qbound : (D.q:ℤ)^2 < 96 := by
    apply lt_of_mul_lt_mul_left (a:=(D.q:ℤ)^6) _ (by positivity)
    nlinarith only [A₃,B,C₂']
  have qsmall : D.q<10 := by
    by_contra! h
    have H : (10:ℤ) ≤ D.q := by exact_mod_cast h
    nlinarith only [qbound,pow_le_pow_left₀ (by decide : (0:ℤ)≤10) H 2]
  have eqQ := floor_case D.hq D.q4 qsmall
  norm_num [eqQ] at A
  have psmall : D.p<10 := by
    by_contra! h
    have H : (10:ℤ) ≤ D.p := by exact_mod_cast h
    nlinarith only [A,pow_le_pow_left₀ (by decide : (0:ℤ)≤10) H 2]
  exact D.pq ((floor_case D.hp D.p4 psmall).trans eqQ.symm)

/-- In 0020/0201/0202 the three inequalities force a repeated prime. -/
theorem excluded_0020_0201_0202 (D : PrimeWords)
    (L : HasLayout D (profile 20 201 202)) (nz : HasNonzero D (profile 20 201 202)) : False := by
  let I := profile 20 201 202
  let W := words D I
  have C₁ := exponent_bound D (I:=I) (by decide) L nz
    0 ![false,true,false] true false false 2 1 2 (by decide) (by decide) (by decide)
  have C₂ := exponent_bound D (I:=I) (by decide) L nz
    2 ![false,false,false] true false false 6 0 0 (by decide) (by decide) (by decide)
  have P : 0 < (D.p:ℤ) := positive_prime D.hp
  have Q : 0 < (D.q:ℤ) := positive_prime D.hq
  have R : 0 < (D.r:ℤ) := positive_prime D.hr
  have A : (D.r:ℤ)^2 < 2*D.p^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^4*D.q^2*D.r^2) _ (by positivity)
    norm_num [K] at C₁
    nlinarith only [C₁]
  have B : (D.p:ℤ)^6 < 3*D.q^2*D.r^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^6) _ (by positivity)
    norm_num [K] at C₂
    nlinarith only [C₂]
  have C : (D.q:ℤ)^4 < 2*D.p^6 :=
    StageSix.sharp_axis (W:=W) (A:=D.c) (β:=D.b) (C:=D.a)
      D.hr D.hq D.hp D.qr D.pq.symm D.qo D.po D.nc D.nb D.na L
      2 ![true,false,false] 0 1 2 (by decide) (by decide) (by decide) 4 2 0 6 (by decide)
      (by dsimp only [W,I]; unpack_word)
      (by dsimp only [W,I]; unpack_word)
      (by refine ⟨(star D.a)^6*D.c^2,?_⟩; dsimp only [W,I]; unpack_word)
      (by decide) (by decide)
  have qbound : (D.q:ℤ)^2 < 6*D.r^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.q:ℤ)^2) _ (by positivity)
    nlinarith only [B,C]
  have qb := mul_lt_mul_of_pos_right qbound (show 0<(D.r:ℤ)^2 by positivity)
  have A₂ := pow_lt_pow_left₀ A (by positivity) (by decide : (2:ℕ)≠0)
  have pbound : (D.p:ℤ)^2 < 72 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^4) _ (by positivity)
    nlinarith only [B,qb,A₂]
  have psmall : D.p<10 := by
    by_contra! h
    have H : (10:ℤ) ≤ D.p := by exact_mod_cast h
    nlinarith only [pbound,pow_le_pow_left₀ (by decide : (0:ℤ)≤10) H 2]
  have eqP := floor_case D.hp D.p4 psmall
  norm_num [eqP] at A
  have rsmall : D.r<10 := by
    by_contra! h
    have H : (10:ℤ) ≤ D.r := by exact_mod_cast h
    nlinarith only [A,pow_le_pow_left₀ (by decide : (0:ℤ)≤10) H 2]
  exact D.pr (eqP.trans (floor_case D.hr D.r4 rsmall).symm)

theorem square_excluded_0020_0120_0221 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 20 120 221)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (excluded_0020_0120_0221 D) lines distinct fit

theorem square_excluded_0020_0201_0202 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 20 201 202)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (excluded_0020_0201_0202 D) lines distinct fit

#print axioms square_excluded_0020_0120_0221
#print axioms square_excluded_0020_0201_0202
#print axioms excluded_0020_0120_0221
#print axioms excluded_0020_0201_0202
end ThreePrimeResidual.CubedContent
