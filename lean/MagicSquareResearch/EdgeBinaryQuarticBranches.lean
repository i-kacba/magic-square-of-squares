import MagicSquareResearch.EdgeSingleCover
import MagicSquareResearch.ResidueBranches

/-! The four branches of the upper cover from signed, integral paired roots. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open MagicSquares.Witness.SmoothEdge

private theorem int_unit_value {p : ℕ} {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    padicValRat p (a : ℚ) = 0 := by
  have dv : ¬ (p : ℤ) ∣ a := by
    rintro ⟨c, rfl⟩
    exact ha (by rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd dv]
  rfl

private theorem small_constant_value {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (size : n < p^4) :
    0 ≤ padicValRat p (n : ℚ) ∧ padicValRat p (n : ℚ) < 4 := by
  rw [padicValRat.of_nat]
  refine ⟨by positivity, ?_⟩
  have B : padicValNat p n < 4 := by
    by_contra! h
    exact (not_le_of_gt size) (Nat.le_of_dvd hn ((padicValNat_dvd_iff 4 n).mpr (Or.inr h)))
  exact_mod_cast B

private theorem sign_of_square_eq {F : Type*} [Field F] {x y : F} (h : y^2 = x^2) :
    y = x ∨ y = -x := by
  have hh : (y-x)*(y+x)=0 := by linear_combination h
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private theorem pair_sign {p f c : ℕ} [Fact p.Prime] {a b : ℤ}
    (pf : p ∣ f) (eq : b^2-a^2=(c : ℤ)*(f : ℤ)^4) :
    (b : ZMod p) = (a : ZMod p) ∨ (b : ZMod p) = -(a : ZMod p) := by
  apply sign_of_square_eq
  have E := congrArg (fun z : ℤ => (z : ZMod p)) eq
  push_cast at E
  rw [(ZMod.natCast_eq_zero_iff f p).mpr pf] at E
  simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero, sub_eq_zero] using E

private theorem sum_nonzero {f c : ℕ} {a b : ℤ} (fp : 0 < f) (cp : 0 < c)
    (eq : b^2-a^2=(c : ℤ)*(f : ℤ)^4) : a+b ≠ 0 := by
  intro z
  have prod : (a+b)*(b-a)=(c : ℤ)*(f : ℤ)^4 := by linear_combination eq
  rw [z, zero_mul] at prod
  exact (by positivity : 0 < (c : ℤ)*(f : ℤ)^4).ne' prod.symm

private theorem sum_value {p f c : ℕ} [Fact p.Prime] {a b : ℤ}
    (two : (2 : ZMod p) ≠ 0) (fp : 0 < f) (cp : 0 < c) (pf : p ∣ f)
    (az : (a : ZMod p) ≠ 0) (eq : b^2-a^2=(c : ℤ)*(f : ℤ)^4) :
    padicValRat p ((a+b : ℤ) : ℚ) =
      if (b : ZMod p) = (a : ZMod p) then 0 else
        padicValRat p (c : ℚ) + 4*padicValRat p (f : ℚ) := by
  split_ifs with same
  · apply int_unit_value
    push_cast
    rw [same, ← two_mul]
    exact mul_ne_zero two az
  · have opp := (pair_sign pf eq).resolve_left same
    have d : ((b-a : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [opp, sub_eq_add_neg, ← neg_add, ← two_mul]
      exact neg_ne_zero.mpr (mul_ne_zero two az)
    have dz : (b-a : ℤ) ≠ 0 := by
      intro z
      exact d (by rw [z, Int.cast_zero])
    have prod : ((((a+b)*(b-a) : ℤ)) : ℚ)=(c : ℚ)*(f : ℚ)^4 := by
      exact_mod_cast (show (a+b)*(b-a)=(c : ℤ)*(f : ℤ)^4 by linear_combination eq)
    have val := congrArg (padicValRat p) prod
    rw [Int.cast_mul, padicValRat.mul (by exact_mod_cast sum_nonzero fp cp eq) (by exact_mod_cast dz),
      int_unit_value d, add_zero, padicValRat.mul (by exact_mod_cast cp.ne') (by positivity),
      padicValRat.pow] at val
    simpa only [Nat.cast_ofNat] using val

private theorem product_value {p f : ℕ} [Fact p.Prime] {x y : ℤ} {t : ℚ}
    (fp : 0 < f) (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : t = ((x : ℚ)*(y : ℚ))/(f : ℚ)^4) :
    padicValRat p t = padicValRat p (x : ℚ) + padicValRat p (y : ℚ) - 4*padicValRat p (f : ℚ) := by
  have xq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have yq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [eq, padicValRat.div (mul_ne_zero xq yq) (by positivity), padicValRat.mul xq yq, padicValRat.pow]
  norm_num only [Nat.cast_ofNat]

/-- At each cofactor prime the two comparisons of the signed paired products
label the four projective branches. High valuation means at least four, which
keeps the two branches separate even at 17, where their abscissae coincide. -/
theorem signed_product_branches {p f : ℕ} (hp : p.Prime) (large : 17 ≤ p) (fp : 0 < f)
    (pf : p ∣ f) {a b c : ℤ} {t : ℚ} (az : (a : ZMod p) ≠ 0)
    (ab : b^2-a^2=51*(f : ℤ)^4) (ac : c^2-a^2=4851*(f : ℤ)^4)
    (et : t = ((((a+b : ℤ) : ℚ))*((a+c : ℤ) : ℚ))/(f : ℚ)^4)
    (es : t+51 = ((((a+b : ℤ) : ℚ))*((b+c : ℤ) : ℚ))/(f : ℚ)^4)
    (eu : t+4851 = ((((a+c : ℤ) : ℚ))*((b+c : ℤ) : ℚ))/(f : ℚ)^4) :
    let A : ZMod p := a
    let B : ZMod p := b
    let C : ZMod p := c
    (padicValRat p t < 0 ↔ B=A ∧ C=A) ∧
    (4 ≤ padicValRat p t ↔ B= -A ∧ C= -A) ∧
    (4 ≤ padicValRat p (t+51) ↔ B= -A ∧ C=A) ∧
    (4 ≤ padicValRat p (t+4851) ↔ B=A ∧ C= -A) := by
  intro A B C
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp z
    exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) d)
  have pd : 4851 < p^4 :=
    (by decide : 4851 < 17^4).trans_le (Nat.pow_le_pow_left large _)
  have v51 := small_constant_value (p := p) (n := 51) (by decide) ((by decide : 51 < 4851).trans pd)
  have v4851 := small_constant_value (p := p) (n := 4851) (by decide) pd
  have v4800 := small_constant_value (p := p) (n := 4800) (by decide) ((by decide : 4800 < 4851).trans pd)
  have vF : 1 ≤ padicValRat p (f : ℚ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero fp.ne').mp pf)
  have bc : c^2-b^2=4800*(f : ℤ)^4 := by linear_combination ac-ab
  have bs : B=A ∨ B= -A := pair_sign pf ab
  have cs : C=A ∨ C= -A := pair_sign pf ac
  have bz : B ≠ 0 := by rcases bs with h | h <;> rw [h] <;> simpa using az
  have ne : A ≠ -A := by
    intro H
    apply mul_ne_zero two (show A ≠ 0 from az)
    calc 2*A = A+A := two_mul A
         _ = -A+A := congrArg (·+A) H
         _ = 0 := neg_add_cancel A
  have nab := sum_nonzero fp (by decide : 0 < 51) ab
  have nac := sum_nonzero fp (by decide : 0 < 4851) ac
  have nbc := sum_nonzero fp (by decide : 0 < 4800) bc
  have vab := sum_value two fp (by decide : 0 < 51) pf az ab
  have vac := sum_value two fp (by decide : 0 < 4851) pf az ac
  have vbc := sum_value two fp (by decide : 0 < 4800) pf bz bc
  change _ = (if B=A then 0 else _) at vab
  change _ = (if C=A then 0 else _) at vac
  change _ = (if C=B then 0 else _) at vbc
  have Vt := product_value (p := p) fp nab nac et
  have Vs := product_value (p := p) fp nab nbc es
  have Vu := product_value (p := p) fp nac nbc eu
  rw [vab, vac] at Vt
  rw [vab, vbc] at Vs
  rw [vac, vbc] at Vu
  norm_num only [Nat.cast_ofNat] at v51 v4851 v4800 Vt Vs Vu
  simp only [padicValRat.of_nat] at vF
  rcases bs with hB | hB <;> rcases cs with hC | hC <;>
    simp [hB, hC, ne, Ne.symm ne] at Vt Vs Vu ⊢ <;> omega

/-- Signed coordinates upstairs, before the absolute values used for square tests. -/
def signedA (t y : ℚ) := (t^2-247401)/(2*y)
def signedB (t y : ℚ) := ((t+51)^2+244800)/(2*y)
def signedC (t y : ℚ) := ((t+4851)^2-23284800)/(2*y)

theorem signed_upper_products {t y : ℚ} (hy : y ≠ 0)
    (cubic : y^2=t*(t+51)*(t+4851)) :
    t = (signedA t y+signedB t y)*(signedA t y+signedC t y) ∧
    t+51 = (signedA t y+signedB t y)*(signedB t y+signedC t y) ∧
    t+4851 = (signedA t y+signedC t y)*(signedB t y+signedC t y) := by
  unfold signedA signedB signedC
  refine ⟨?_,?_,?_⟩
  · field_simp [hy]
    linear_combination 4*t*cubic
  · field_simp [hy]
    linear_combination 4*(t+51)*cubic
  · field_simp [hy]
    linear_combination 4*(t+4851)*cubic

#print axioms signed_product_branches
#print axioms signed_upper_products

end MagicSquareCenter.EdgeBinaryQuartic
