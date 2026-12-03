import MagicSquareResearch.Edge01SelmerImageRealRows

/-! The two inert factors force even 17-adic valuation of the rational
component of the actual Edge01 evaluation on every divisor class. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

open Edge01Abel Edge01SelmerRank
open Edge01SelmerImageNorm (pairValue pair_norm norm_rows norm_nonzero)
open Edge01SelmerImageReal (nsqA nsqB fullTwo_real_exists)
open MagicSquareCenter.MixedDyadicDivisors (squareClass)
noncomputable section

private theorem prime17 : Nat.Prime 17 := by decide
local instance : Fact (Nat.Prime 17) := ⟨prime17⟩

theorem nonsquare105 : ∀ t : ZMod 17, t^2≠(105:ZMod 17) := by decide +kernel
theorem nonsquare385 : ∀ t : ZMod 17, t^2≠(385:ZMod 17) := by decide +kernel

/-- At this inert place a norm is divisible by 17 exactly when both
integral coordinates are divisible by 17. -/
theorem norm_divisibility (D : ℕ) (nsq : ∀ t : ZMod 17, t^2≠(D:ZMod 17))
    (x y : ℤ) :
    (17:ℤ) ∣ x^2-(D:ℤ)*y^2 ↔ (17:ℤ)∣x ∧ (17:ℤ)∣y := by
  constructor
  · intro h
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2-(D:ℤ)*y^2) 17).mpr h
    push_cast at H
    have E : (x:ZMod 17)^2=(D:ZMod 17)*(y:ZMod 17)^2 := sub_eq_zero.mp H
    have Y : (y:ZMod 17)=0 := by
      by_contra yn
      apply nsq ((x:ZMod 17)/(y:ZMod 17))
      rw [div_pow,E,mul_div_cancel_right₀ _ (pow_ne_zero _ yn)]
    rw [Y,zero_pow (by decide : 2≠0),mul_zero] at E
    have X : (x:ZMod 17)=0 := by
      by_contra nx
      exact pow_ne_zero 2 nx E
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp X,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp Y⟩
  · rintro ⟨H,J⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    have X := (ZMod.intCast_zmod_eq_zero_iff_dvd x 17).mpr H
    have Y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 17).mpr J
    push_cast
    simp [X,Y]

private theorem square_scale_even (t : ℚ) : Even (padicValRat 17 (t^2)) := by
  rw [padicValRat.pow]
  exact ⟨padicValRat 17 t,by push_cast; ring⟩

private theorem integral_norm_even (D : ℕ) (nsq : ∀ t : ZMod 17, t^2≠(D:ZMod 17))
    (x y : ℤ) : Even (padicValRat 17 ((x:ℚ)^2-(D:ℚ)*(y:ℚ)^2)) := by
  induction h : x.natAbs+y.natAbs using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases zero : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := zero
      simp
    by_cases div : (17:ℤ) ∣ x^2-(D:ℤ)*y^2
    · obtain ⟨⟨r,rr⟩,⟨s,ss⟩⟩ := (norm_divisibility D nsq x y).mp div
      have l : r.natAbs+s.natAbs<n := by
        have positive : 0<r.natAbs+s.natAbs := by
          by_contra! p
          have R : r.natAbs=0 := by omega
          have S : s.natAbs=0 := by omega
          have rz := Int.natAbs_eq_zero.mp R
          have sz := Int.natAbs_eq_zero.mp S
          exact zero ⟨by simp [rr,rz],by simp [ss,sz]⟩
        rw [rr,ss,Int.natAbs_mul,Int.natAbs_mul] at h
        change 17*r.natAbs+17*s.natAbs=n at h
        omega
      have F : (x:ℚ)^2-(D:ℚ)*(y:ℚ)^2=
          (17:ℚ)^2*((r:ℚ)^2-(D:ℚ)*(s:ℚ)^2) := by
        rw [rr,ss]
        push_cast
        ring
      rw [F]
      by_cases z : (r:ℚ)^2-(D:ℚ)*(s:ℚ)^2=0
      · simp [z]
      rw [padicValRat.mul (by norm_num) z]
      exact (square_scale_even 17).add (ih _ l r s rfl)
    · have E : (x:ℚ)^2-(D:ℚ)*(y:ℚ)^2=↑(x^2-(D:ℤ)*y^2) := by push_cast; rfl
      rw [E,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd div]
      simp

/-- The arithmetic restriction holds for arbitrary rational coordinates,
including denominators divisible by 17. -/
theorem pair_norm_even (D : ℕ) (nsq : ∀ t : ZMod 17, t^2≠(D:ZMod 17)) (c d : ℚ) :
    Even (padicValRat 17 (c^2-(D:ℚ)*d^2)) := by
  let N : ℚ := (c.den:ℚ)*(d.den:ℚ)
  let x : ℤ := c.num*(d.den:ℤ)
  let y : ℤ := d.num*(c.den:ℤ)
  have cn : (c.den:ℚ)≠0 := by exact_mod_cast c.den_ne_zero
  have dn : (d.den:ℚ)≠0 := by exact_mod_cast d.den_ne_zero
  have nn : N≠0 := mul_ne_zero cn dn
  have C : c=(x:ℚ)/N := by
    calc
      c = (c.num:ℚ)/(c.den:ℚ) := c.num_div_den.symm
      _ = _ := by dsimp [x,N]; push_cast; field_simp
  have E : d=(y:ℚ)/N := by
    calc
      d = (d.num:ℚ)/(d.den:ℚ) := d.num_div_den.symm
      _ = _ := by dsimp [y,N]; push_cast; field_simp
  have F : c^2-(D:ℚ)*d^2=((x:ℚ)^2-(D:ℚ)*(y:ℚ)^2)/N^2 := by
    rw [C,E]
    field_simp
  rw [F]
  by_cases z : (x:ℚ)^2-(D:ℚ)*(y:ℚ)^2=0
  · simp [z]
  rw [padicValRat.div z (pow_ne_zero 2 nn)]
  exact (integral_norm_even D nsq x y).sub (square_scale_even N)

/-- The rational square class of every exact divisor class is
unramified at 17. Any nonzero representative can be used. -/
theorem etaleEvaluation_first_even (G : DivisorClass) {q : ℚ} (qn : q≠0)
    (hq : Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1) :
    Even (padicValRat 17 q) := by
  obtain ⟨_,u,w,_,un,wn,_,hu,hw,_⟩ := fullTwo_real_exists G
  let U := u.1^2-(↑(105:ℕ):ℚ)*u.2^2
  let W := w.1^2-(↑(385:ℕ):ℚ)*w.2^2
  have U₀ : U≠0 := by
    have E : Algebra.norm ℚ (pairValue 105 u)=U := pair_norm 105 nsqA u
    rw [←E]
    exact norm_nonzero un
  have W₀ : W≠0 := by
    have E : Algebra.norm ℚ (pairValue 385 w)=W := pair_norm 385 nsqB w
    rw [←E]
    exact norm_nonzero wn
  have T : Even (padicValRat 17 (q*U*W)) := (norm_rows G q u w qn un wn hq hu hw).2 17 prime17
  rw [padicValRat.mul (mul_ne_zero qn U₀) W₀,padicValRat.mul qn U₀] at T
  have Q := (T.sub (pair_norm_even 385 nonsquare385 w.1 w.2)).sub
    (pair_norm_even 105 nonsquare105 u.1 u.2)
  change Even (padicValRat 17 q + padicValRat 17 U + padicValRat 17 W -
    padicValRat 17 W - padicValRat 17 U) at Q
  simpa only [add_sub_cancel_right] using Q

#print axioms norm_divisibility
#print axioms pair_norm_even
#print axioms etaleEvaluation_first_even
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

