import MagicSquareResearch.SeedOrbitReciprocal
import MagicSquareResearch.SeedOrbitRegularResidues

/-! Slope-leg tests on actual scalar multiples, including nonsingular reductions
at primes occurring to the first power in either leg. -/
namespace MagicSquareCoupledAbscissa.SeedOrbit

private theorem to_ladder {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (atPoint : (n•P).xRep=![x^2,1]) :
    let p := (ladder a b n.natAbs.bits).1
    p.2≠0 ∧ x^2=(p.1:ℚ)/p.2 := by
  have H : (n.natAbs•P).xRep=![x^2,1] := by
    cases n with
    | ofNat j => simpa using atPoint
    | negSucc j => simpa [negSucc_zsmul] using atPoint
  obtain ⟨c,nz,cx,cz⟩ := (ladder_group ha hb P seedX n.natAbs.bits).1
  rw [index_bits,H] at cx cz
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at cx cz
  exact ⟨fun h => nz (by simpa [h] using cz.symm),by rw [cx,cz]; field_simp [nz]⟩

theorem group_denominator_sieve {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (atPoint : (n•P).xRep=![x^2,1])
    {m : ℕ} (kb : (b:ZMod m)^2=0) (A : (ZMod m)ˣ) (ka : (a:ZMod m)=A) :
    ∀ k : ℤ, k=0 ∨ k=1 ∨ k= -1 →
      IsSquare (2*(1+(n:ZMod m)^2)+(k:ZMod m)*8*((b:ZMod m)*↑A⁻¹)*(n:ZMod m)^2) := by
  obtain ⟨fv,xv⟩ := to_ladder ha hb P seedX n atPoint
  have N : ((n.natAbs:ZMod m)^2)=(n:ZMod m)^2 := by
    have H : (n.natAbs:ℤ)^2=n^2 := by rw [Int.natCast_natAbs,sq_abs]
    simpa only [map_pow, Int.coe_castRingHom, Int.cast_natCast] using congrArg (Int.castRingHom (ZMod m)) H
  intro k hk
  simpa only [index_bits,N] using denominator_sieve ha hb n.natAbs.bits h fv xv kb A ka k hk

private theorem sharp {p : ℕ} (hp : p.Prime) (odd : Odd p) {n l : ℤ} (L : (ZMod (p^2))ˣ)
    (hl : (l:ZMod (p^2))^2=0) (nz : (l:ZMod (p^2))≠0)
    (tests : ∀ k : ℤ, k=0 ∨ k=1 ∨ k= -1 →
      IsSquare (2*(1+(n:ZMod (p^2))^2)+(k:ZMod (p^2))*8*((l:ZMod (p^2))*↑L⁻¹)*(n:ZMod (p^2))^2)) :
    IsSquare (2*(1+(n:ZMod p)^2)) ∧ 2*(1+(n:ZMod p)^2)≠0 := by
  have z : ((l:ZMod (p^2))*↑L⁻¹)^2=0 := by simp [mul_pow,hl]
  have z' : (l:ZMod (p^2))*↑L⁻¹≠0 := by
    intro eq
    exact nz (by simpa [mul_assoc] using congrArg (·*(L:ZMod (p^2))) eq)
  have H := regular_center_residue hp odd (n:=(n:ZMod (p^2))) z z'
    (by simpa only [Int.cast_zero,zero_mul,add_zero] using tests 0 (Or.inl rfl))
    (by simpa only [Int.cast_one,one_mul] using tests 1 (Or.inr (Or.inl rfl)))
  simpa only [map_intCast] using H

/-- At p exactly dividing either leg and prime to the other, the center index
form must be a nonzero quadratic residue modulo p. -/
theorem prime_once_either_leg {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (atPoint : (n•P).xRep=![x^2,1])
    {p : ℕ} (hp : p.Prime) (odd : Odd p)
    (leg : (((p:ℤ) ∣ a ∧ ¬(p:ℤ)^2 ∣ a) ∧ IsUnit (b:ZMod (p^2))) ∨
           (((p:ℤ) ∣ b ∧ ¬(p:ℤ)^2 ∣ b) ∧ IsUnit (a:ZMod (p^2)))) :
    IsSquare (2*(1+(n:ZMod p)^2)) ∧ 2*(1+(n:ZMod p)^2)≠0 := by
  have cast_leg (l : ℤ) (hl : (p:ℤ) ∣ l ∧ ¬(p:ℤ)^2 ∣ l) :
      (l:ZMod (p^2))^2=0 ∧ (l:ZMod (p^2))≠0 := by
    have D := pow_dvd_pow_of_dvd hl.1 2
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd (l^2) (p^2)).mpr (by exact_mod_cast D)
    exact ⟨by simpa only [Int.cast_pow] using E,
      fun H => hl.2 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd l (p^2)).mp H)⟩
  rcases leg with ⟨h₁,B,hB⟩ | ⟨h₂,A,hA⟩
  · have c := cast_leg a h₁
    exact sharp hp odd B c.1 c.2 (group_sieve ha hb P seedX n h atPoint c.1 B hB.symm)
  · have c := cast_leg b h₂
    exact sharp hp odd A c.1 c.2 (group_denominator_sieve ha hb P seedX n h atPoint c.1 A hA.symm)

/-- Necessary index classes on the seed orbit for slope 20/21. -/
theorem indices_twenty_twentyone (P : (curve (coefficient 20 21)).Point)
    (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (h : Conditions x ((20:ℚ)/21)) (atPoint : (n•P).xRep=![x^2,1]) :
    (n%8=1 ∨ n%8=7) ∧ (n:ZMod 3)≠0 ∧
    ((n:ZMod 5)=1 ∨ (n:ZMod 5)= -1) ∧
    ((n:ZMod 7)=0 ∨ (n:ZMod 7)=1 ∨ (n:ZMod 7)= -1) := by
  have H := @prime_once_either_leg 20 21 (by decide) (by decide) P seedX n x h atPoint
  have h3 := H (p:=3) (by decide) (by decide) (Or.inr (by decide +kernel))
  have h5 := H (p:=5) (by decide) (by decide) (Or.inl (by decide +kernel))
  have h7 := H (p:=7) (by decide) (by decide) (Or.inr (by decide +kernel))
  have t3 : ∀ u : ZMod 3, IsSquare (2*(1+u^2)) → 2*(1+u^2)≠0 → u≠0 := by
    unfold IsSquare; decide +kernel
  have t5 : ∀ u : ZMod 5, IsSquare (2*(1+u^2)) → 2*(1+u^2)≠0 → u=1 ∨ u= -1 := by
    unfold IsSquare; decide +kernel
  have t7 : ∀ u : ZMod 7, IsSquare (2*(1+u^2)) → 2*(1+u^2)≠0 → u=0 ∨ u=1 ∨ u= -1 := by
    unfold IsSquare; decide +kernel
  exact ⟨full_lift_integer_multiple (a:=20) (b:=21) (by decide) (by decide) P seedX n h atPoint,
    t3 _ h3.1 h3.2,t5 _ h5.1 h5.2,t7 _ h7.1 h7.2⟩

/-- At every modulus tested by either leg, an explicit infinite arithmetic
progression of integer indices passes every normalized square test. -/
theorem surviving_indices {a b : ℤ} (q : ℤ) (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1)
    {m : ℕ} (hm : (a:ZMod m)^2=0 ∨ (b:ZMod m)^2=0)
    (j : ZMod m) (hj : j^2=0) (k : ZMod m) :
    let n : ℤ := sgn + 8*a^2*b^2*q
    (n%8=1 ∨ n%8=7) ∧ IsSquare (2*(1+(n:ZMod m)^2)+k*8*j*(n:ZMod m)^2) := by
  dsimp only
  constructor
  · rcases hs with rfl|rfl <;> simp [Int.add_emod,Int.mul_emod]
  · apply seed_residue_survives _ hj
    push_cast
    rcases hm with ha|hb <;> rcases hs with rfl|rfl <;> simp_all

theorem twenty_twentyone_class_count :
    ((List.range 840).filter (fun n =>
      (n%8 == 1 || n%8 == 7) && n%3 != 0 && (n%5 == 1 || n%5 == 4) &&
        (n%7 == 0 || n%7 == 1 || n%7 == 6))).length = 24 := by
  decide +kernel

#print axioms twenty_twentyone_class_count
#print axioms indices_twenty_twentyone
#print axioms surviving_indices
#print axioms group_denominator_sieve
#print axioms prime_once_either_leg
end MagicSquareCoupledAbscissa.SeedOrbit
