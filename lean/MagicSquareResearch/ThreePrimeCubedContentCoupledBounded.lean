import MagicSquareResearch.ThreePrimeCubedContentCoupledPair

/-! A complete finite reduction for one two-star profile. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter StageTwo Physical
open Physical.Binary.ThreeBlock

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small_cases :
    ∀ p : Fin 21, p.val.Prime → p.val % 4 = 1 →
    ∀ q : Fin 21, q.val.Prime → q.val % 4 = 1 → p.val ≠ q.val →
    ∀ r : Fin 250, r.val.Prime → r.val % 4 = 1 → p.val ≠ r.val → q.val ≠ r.val →
    ¬ (p.val^6 < 3*q.val^2*r.val^2 ∧ q.val^4 < 2*p.val^2*r.val ∧
      r.val^4 < 2*p.val^6*q.val) := by
  decide +kernel

/-- All solutions of the three coupled inequalities fall into the finite
prime box checked above. The box is an implication of the inequalities. -/
private theorem impossible_bounds (D : PrimeWords)
    (A : (D.p:ℤ)^6 < 3*(D.q:ℤ)^2*(D.r:ℤ)^2)
    (B : (D.q:ℤ)^4 < 2*(D.p:ℤ)^2*D.r)
    (C : (D.r:ℤ)^4 < 2*(D.p:ℤ)^6*D.q) : False := by
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  change p^6 < 3*q^2*r^2 at A
  change q^4 < 2*p^2*r at B
  change r^4 < 2*p^6*q at C
  have P : 0 < p := positive_prime D.hp
  have Q : 0 < q := positive_prime D.hq
  have R : 0 < r := positive_prime D.hr
  have powA := pow_lt_pow_left₀ A (by positivity) (by decide : (3:ℕ)≠0)
  have powB := pow_lt_pow_left₀ B (by positivity) (by decide : (2:ℕ)≠0)
  have powC := pow_lt_pow_left₀ C (by positivity) (by decide : (2:ℕ)≠0)
  have hP : p^2 < 432 := by
    have chain : (p^6)^3*(q^4)^2*(r^4)^2 < 432*p^16*q^8*r^8 := calc
      _ < (3*q^2*r^2)^3*(q^4)^2*(r^4)^2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right powA (by positivity)) (by positivity)
      _ < (3*q^2*r^2)^3*(2*p^2*r)^2*(r^4)^2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left powB (by positivity)) (by positivity)
      _ < (3*q^2*r^2)^3*(2*p^2*r)^2*(2*p^6*q)^2 :=
        mul_lt_mul_of_pos_left powC (by positivity)
      _ = _ := by ring
    apply lt_of_mul_lt_mul_right (a:=p^16*q^8*r^8) _ (by positivity : 0 ≤ p^16*q^8*r^8)
    linarith only [chain]
  have p20 : p ≤ 20 := by
    by_contra! h
    have h' : (21:ℤ) ≤ p := by omega
    nlinarith only [hP,pow_le_pow_left₀ (by decide : (0:ℤ)≤21) h' 2]
  have q20 : q ≤ 20 := by
    by_contra! h
    have h' : (21:ℤ) ≤ q := by omega
    have powB4 := pow_lt_pow_left₀ B (by positivity) (by decide : (4:ℕ)≠0)
    have chain : (q^4)^4 < 32*p^14*q := calc
      _ < (2*p^2*r)^4 := powB4
      _ = 16*p^8*r^4 := by ring
      _ < 16*p^8*(2*p^6*q) := mul_lt_mul_of_pos_left C (by positivity)
      _ = _ := by ring
    have hQ : q^15 < 32*p^14 := by
      apply lt_of_mul_lt_mul_right (a:=q) _ Q.le
      linarith only [chain]
    nlinarith only [hQ,pow_le_pow_left₀ (by decide : (0:ℤ)≤21) h' 15,
      pow_le_pow_left₀ P.le p20 14]
  have r250 : r < 250 := by
    by_contra! h
    have hprod := mul_le_mul
      (pow_le_pow_left₀ P.le p20 6) q20 Q.le (by positivity : 0 ≤ (20:ℤ)^6)
    nlinarith only [C,hprod,pow_le_pow_left₀ (by decide : (0:ℤ)≤250) h 4]
  have pm : D.p < 21 := by
    have H : (D.p:ℤ) < 21 := by change p < 21; omega
    exact_mod_cast H
  have qm : D.q < 21 := by
    have H : (D.q:ℤ) < 21 := by change q < 21; omega
    exact_mod_cast H
  have rm : D.r < 250 := by
    change (D.r:ℤ) < 250 at r250
    exact_mod_cast r250
  dsimp only [p,q,r] at A B C
  exact small_cases ⟨D.p,pm⟩ D.hp D.p4 ⟨D.q,qm⟩ D.hq D.q4 D.pq
    ⟨D.r,rm⟩ D.hr D.r4 D.pr D.qr
    ⟨by change D.p^6 < 3*D.q^2*D.r^2; exact_mod_cast A,
      by change D.q^4 < 2*D.p^2*D.r; exact_mod_cast B,
      by change D.r^4 < 2*D.p^6*D.q; exact_mod_cast C⟩

theorem excluded_bounded_0020_0122_0201 (D : PrimeWords)
    (L : HasLayout D (profile 20 122 201)) (nz : HasNonzero D (profile 20 122 201)) : False := by
  let I := profile 20 122 201
  have E := exponent_bound D (I:=I) (by decide) L nz
    2 ![false,false,false] true false false 6 0 0 (by decide) (by decide) (by decide)
  have A : (D.p:ℤ)^6 < 3*(D.q:ℤ)^2*(D.r:ℤ)^2 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)^6) _ (by positivity)
    norm_num [K] at E
    nlinarith only [E]
  obtain ⟨σ,H⟩ := signed_layout L
  have B : (D.q:ℤ)^4 < 2*((D.p:ℤ)^2*(D.r:ℤ)^1) :=
    (show PairSpec from ⟨false,1,2,3,2,1⟩).height D (I:=profile 20 122 201) (by decide) H (by decide)
  have C : (D.r:ℤ)^4 < 2*((D.p:ℤ)^6*(D.q:ℤ)^1) :=
    (show PairSpec from ⟨true,3,0,1,6,1⟩).height D (I:=profile 20 122 201) (by decide) H (by decide)
  exact impossible_bounds D A (by simpa only [pow_one,mul_assoc] using B)
    (by simpa only [pow_one,mul_assoc] using C)

theorem square_excluded_bounded_0020_0122_0201 (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D (profile 20 122 201)) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False :=
  excluded_of_lines (excluded_bounded_0020_0122_0201 D) lines distinct fit

#print axioms square_excluded_bounded_0020_0122_0201
end ThreePrimeResidual.CubedContent.Coupled
