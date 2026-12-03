import MagicSquareResearch.MixedPairHalfQuotients

/-! The three genus-two models and the reduction of their common square
condition to two residue disks at seven. -/

namespace MagicSquareCenter.MixedGenusTwo

open MixedPairHalf

/-- The projective change of variables from the r-models to the three
quotients of the octic. This is a change on the curves themselves. -/
theorem models_equivalent {r : ℚ} (h : 1+r≠0) (v : ℚ) :
    let x := (1-r)/(1+r)
    let w := 4*v/(1+r)^3
    (v^2=(1-r^2)*quartic r ↔ w^2=x*D x) ∧
    (v^2=2*(1+r)*quartic r ↔ w^2=(1+x)*D x) ∧
    (v^2=2*(1-r)*quartic r ↔ w^2=x*(1+x)*D x) := by
  let x := (1-r)/(1+r)
  let c := 4/(1+r)^3
  have cn : c≠0 := div_ne_zero (by decide) (pow_ne_zero _ h)
  have w : 4*v/(1+r)^3=c*v := by dsimp [c]; ring
  change (_ ↔ (4*v/(1+r)^3)^2=x*D x) ∧
    (_ ↔ (4*v/(1+r)^3)^2=(1+x)*D x) ∧
    (_ ↔ (4*v/(1+r)^3)^2=x*(1+x)*D x)
  rw [w,mul_pow]
  have lift {A B : ℚ} (E : c^2*A=B) : v^2=A ↔ c^2*v^2=B := by
    rw [←E,mul_right_inj' (pow_ne_zero _ cn)]
  refine ⟨lift ?_,lift ?_,lift ?_⟩ <;> dsimp [x,c,D,quartic] <;> field_simp [h] <;> ring

private def quarticForm {R : Type*} [Ring R] (a b : R) : R :=
  a^4-16*a^3*b+126*a^2*b^2+80*a*b^3+b^4

private theorem residue_table : ∀ a b : ZMod 7, IsSquare (a*b) →
    IsSquare (b^2+a*b) → IsSquare (quarticForm a b) → a=0 ∨ b=0 := by
  unfold IsSquare
  decide +kernel

/-- The simultaneous square tests meet only the zero and infinity disks
on the first projective model at seven. -/
theorem zero_or_infinity_mod_seven {x : ℚ} (X : IsSquare x) (Y : IsSquare (D x))
    (S : IsSquare (1+x)) : 7∣x.num.natAbs ∨ 7∣x.den := by
  let a := x.num
  let b : ℤ := x.den
  have bz : (b:ℚ)≠0 := by
    dsimp [b]
    exact_mod_cast x.den_ne_zero
  have rep : x=(a:ℚ)/(b:ℚ) := by simpa [a,b] using x.num_div_den.symm
  have first : IsSquare (a*b) := by
    apply Rat.isSquare_intCast_iff.mp
    have E : ((a*b:ℤ):ℚ)=x*(b:ℚ)^2 := by
      push_cast
      rw [rep]
      field_simp [bz]
    rw [E]
    exact X.mul (show IsSquare ((b:ℚ)^2) from ⟨b,pow_two _⟩)
  have second : IsSquare (b^2+a*b) := by
    apply Rat.isSquare_intCast_iff.mp
    have E : ((b^2+a*b:ℤ):ℚ)=(1+x)*(b:ℚ)^2 := by
      push_cast
      rw [rep]
      field_simp [bz]
    rw [E]
    exact S.mul (show IsSquare ((b:ℚ)^2) from ⟨b,pow_two _⟩)
  have third : IsSquare (quarticForm a b) := by
    apply Rat.isSquare_intCast_iff.mp
    have E : (quarticForm a b:ℤ)=(D x)*((b:ℚ)^2)^2 := by
      simp only [quarticForm,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
      rw [rep]
      unfold D
      field_simp [bz]
    rw [E]
    exact Y.mul (show IsSquare (((b:ℚ)^2)^2) from ⟨(b:ℚ)^2,pow_two _⟩)
  have F := first.map (Int.castRingHom (ZMod 7))
  have G := second.map (Int.castRingHom (ZMod 7))
  have J := third.map (Int.castRingHom (ZMod 7))
  have E := residue_table (a:ZMod 7) (b:ZMod 7) (by simpa using F) (by simpa using G)
    (by simpa [quarticForm] using J)
  rcases E with H|H
  · exact Or.inl (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp H))
  · exact Or.inr (by simpa only [b,Int.natCast_dvd_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp H)

/-- The only global geometric input still needed by the integration
kernel is uniqueness in the two indicated disks. -/
def DiskUniqueness : Prop :=
  ∀ x w : ℚ, w^2=x*D x → 7∣x.num.natAbs ∨ 7∣x.den → x=0

theorem excluded_of_disk_uniqueness (H : DiskUniqueness) {u y s : ℚ} (un : u≠0)
    (Y : y^2=SquarefreeDoublePair.mixedOctic u) (S : s^2=1+u^2) : False := by
  have tests := (common_abscissa_iff (u^2)).mp ⟨u,y,s,rfl,Y,S⟩
  have eq := (genus_two_quotients Y S).1
  exact pow_ne_zero 2 un (H _ _ eq (zero_or_infinity_mod_seven tests.1 tests.2.1 tests.2.2))

#print axioms models_equivalent
#print axioms zero_or_infinity_mod_seven
#print axioms excluded_of_disk_uniqueness
end MagicSquareCenter.MixedGenusTwo
