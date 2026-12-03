import MagicSquareResearch.BinaryTraceDescent

/-! Arithmetic in the cubic order used by the 2-descent on X₁(11). -/
namespace HeavyCornerEleven

abbrev Coeffs (R : Type*) := R × R × R

def cubic {R : Type*} [CommRing R] (x : R) : R := x^3-2*x^2+2

def normForm {R : Type*} [CommRing R] (a b : R) : R :=
  a^3-4*a^2*b+16*b^3

def mulCoeffs {R : Type*} [CommRing R] (a b : Coeffs R) : Coeffs R :=
  let (u,v,w) := a
  let (r,s,t) := b
  let c₃ := v*t+w*s
  let c₄ := w*t
  (u*r-2*c₃-4*c₄, u*s+v*r-2*c₄, u*t+v*s+w*r+2*c₃+4*c₄)

def mapCoeffs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Coeffs R) :
    Coeffs S := (f p.1,f p.2.1,f p.2.2)

theorem map_mulCoeffs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : Coeffs R) :
    mapCoeffs f (mulCoeffs a b) = mulCoeffs (mapCoeffs f a) (mapCoeffs f b) := by
  rcases a with ⟨u,v,w⟩
  rcases b with ⟨r,s,t⟩
  simp [mapCoeffs,mulCoeffs,map_ofNat]

def interpret {R : Type*} [CommRing R] (a : R) (p : Coeffs R) : R :=
  p.1 + p.2.1*a + p.2.2*a^2

theorem interpret_mul {R : Type*} [CommRing R] {a : R} (ha : cubic a = 0)
    (p q : Coeffs R) :
    interpret a (mulCoeffs p q) = interpret a p * interpret a q := by
  rcases p with ⟨u,v,w⟩
  rcases q with ⟨r,s,t⟩
  dsimp only [interpret,mulCoeffs,cubic] at ha ⊢
  linear_combination -(v*t+w*s+w*t*(a+2))*ha

private theorem cast_pair_ne_zero (p : ℕ) [NeZero p] (hp : 1 < p) (t : ℚ) :
    ¬((t.num : ZMod p) = 0 ∧ (t.den : ZMod p) = 0) := by
  rintro ⟨n,d⟩
  have n' : p ∣ t.num.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n)
  have d' : p ∣ t.den := (ZMod.natCast_eq_zero_iff _ _).mp d
  have hd := Nat.dvd_gcd n' d'
  rw [t.reduced.gcd_eq_one] at hd
  exact (not_le_of_gt hp) (Nat.le_of_dvd Nat.one_pos hd)

private theorem homogeneous_no_root (a b c e : ℤ) {p : ℕ} [NeZero p]
    (hp : 1 < p)
    (local_test : ∀ u v : ZMod p,
      a*u^3 + b*u^2*v + c*u*v^2 + e*v^3 = 0 → u = 0 ∧ v = 0)
    (t : ℚ) : (a:ℚ)*t^3 + b*t^2 + c*t + e ≠ 0 := by
  intro root
  have den : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have cleared : (a:ℚ)*(t.num:ℚ)^3 + b*(t.num:ℚ)^2*(t.den:ℚ) +
      c*(t.num:ℚ)*(t.den:ℚ)^2 + e*(t.den:ℚ)^3 = 0 := by
    rw [← Rat.num_div_den t] at root
    field_simp [den] at root
    linear_combination root
  have intEq : a*t.num^3 + b*t.num^2*(t.den:ℤ) + c*t.num*(t.den:ℤ)^2 +
      e*(t.den:ℤ)^3 = 0 := by exact_mod_cast cleared
  have modEq : ((a*t.num^3 + b*t.num^2*(t.den:ℤ) + c*t.num*(t.den:ℤ)^2 +
      e*(t.den:ℤ)^3 : ℤ) : ZMod p) = (0:ℤ) := congrArg (fun z : ℤ => (z:ZMod p)) intEq
  push_cast at modEq
  exact cast_pair_ne_zero p hp t (local_test _ _ modEq)


theorem cubic_no_root (t : ℚ) : cubic t ≠ 0 := by
  have H := homogeneous_no_root 1 (-2) 0 2 (p:=3) (by decide) (by decide) t
  convert H using 1
  simp [cubic]
  ring

theorem model_cubic_no_root (x : ℚ) : 4*x^3-4*x^2+1 ≠ 0 := by
  intro H
  apply cubic_no_root (2*x)
  dsimp [cubic]
  linear_combination 2*H

private def odd4 (a : ZMod 4) : Prop := a=1 ∨ a=3
private instance (a : ZMod 4) : Decidable (odd4 a) := inferInstanceAs (Decidable (_ ∨ _))

private theorem odd4_of_coprime {A B : ℤ} (cop : IsCoprime A B) :
    odd4 (A:ZMod 4) ∨ odd4 (B:ZMod 4) := by
  by_contra! h
  have even (a : ℤ) (e : ¬ odd4 (a:ZMod 4)) : (2:ℤ) ∣ a := by
    have H := (show ∀ x:ZMod 4, ¬ odd4 x → x=0 ∨ x=2 by decide) _ e
    have Z : (ZMod.castHom (show 2∣4 by decide) (ZMod 2)) (a:ZMod 4) = 0 := by
      rcases H with H|H <;> rw [H] <;> decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp (by simpa using Z)
  have hc := (cop.of_isCoprime_of_dvd_left (even A h.1)).isUnit_of_dvd (even B h.2)
  exact (by decide : ¬ (2:ℤ)∣1) (isUnit_iff_dvd_one.mp hc)

private def thetaTest (u v w b c : ZMod 4) : Prop :=
  let p := mulCoeffs (1,-1,0) (mulCoeffs (u,v,w) (u,v,w))
  ¬ (p.2.1 = -2*b^2 ∧ p.2.2=0 ∧ (odd4 p.1 ∨ odd4 b) ∧ c^2=normForm p.1 (b^2))

private instance (u v w b c : ZMod 4) : Decidable (thetaTest u v w b c) := by
  unfold thetaTest
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem theta_table : ∀ u v w b c : ZMod 4, thetaTest u v w b c := by decide

theorem theta_incompatible {A B C u v w : ℤ} (cop : IsCoprime A B)
    (n : C^2=normForm A (B^2))
    (h : mulCoeffs (1,-1,0) (mulCoeffs (u,v,w) (u,v,w)) = (A,-2*B^2,0)) : False := by
  let f := Int.castRingHom (ZMod 4)
  have E : mapCoeffs f (mulCoeffs (1,-1,0) (mulCoeffs (u,v,w) (u,v,w))) =
      mapCoeffs f (A,-2*B^2,0) := congrArg (mapCoeffs f) h
  rw [map_mulCoeffs,map_mulCoeffs] at E
  have K (s : Coeffs ℤ) : mapCoeffs f s = ((s.1:ZMod 4),(s.2.1:ZMod 4),(s.2.2:ZMod 4)) := rfl
  simp only [K, Int.cast_one,Int.cast_neg,Int.cast_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at E
  have N := congrArg (Int.castRingHom (ZMod 4)) n
  have N' : (C:ZMod 4)^2 = normForm (A:ZMod 4) ((B:ZMod 4)^2) := by
    simpa [normForm] using N
  have T := theta_table (u:ZMod 4) (v:ZMod 4) (w:ZMod 4) (B:ZMod 4) (C:ZMod 4)
  dsimp only [thetaTest] at T
  rw [E] at T
  exact T ⟨rfl,rfl,odd4_of_coprime cop,N'⟩

#print axioms cubic_no_root
#print axioms theta_incompatible
end HeavyCornerEleven

