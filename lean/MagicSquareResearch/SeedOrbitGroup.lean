import MagicSquareResearch.SeedOrbitGroupLaw
import MagicSquareResearch.SeedOrbitModEight
import Mathlib.Data.Nat.Bits

/-! Interpretation of the integral differential ladder in the elliptic
group and the resulting index restriction on all integer multiples. -/

namespace MagicSquareCoupledAbscissa.SeedOrbit

open WeierstrassCurve.Affine.Point

abbrev coefficient (a b : ℤ) : ℚ := ((a:ℚ)/b)^2

/-- The two integer coordinates are a nonzero common rational multiple
of the mathlib abscissa vector. Infinity is represented by (1 : 0). -/
def Represents {k : ℚ} (p : Coord) (P : (curve k).Point) : Prop :=
  ∃ c : ℚ, c≠0 ∧ (p.1:ℚ)=c*P.xRep 0 ∧ (p.2:ℚ)=c*P.xRep 1

private def Cross {k : ℚ} (p : Coord) (P : (curve k).Point) : Prop :=
  (p.1:ℚ)*P.xRep 1=(p.2:ℚ)*P.xRep 0

private theorem scale_of_cross {k : ℚ} {p : Coord} {P : (curve k).Point} (h : Cross p P) :
    ∃ c : ℚ, (p.1:ℚ)=c*P.xRep 0 ∧ (p.2:ℚ)=c*P.xRep 1 := by
  cases P with
  | zero =>
    change (p.1:ℚ)*0=(p.2:ℚ)*1 at h
    exact ⟨p.1,by simp [←zero_def],by simpa [←zero_def] using h.symm⟩
  | some x y hP =>
    change (p.1:ℚ)*1=(p.2:ℚ)*x at h
    exact ⟨p.2,by simpa using h,by simp⟩

private theorem represents_of_residue {k : ℚ} {p : Coord} {P : (curve k).Point} {n : ℕ}
    (h : Cross p P) (r : Residue p n) : Represents p P := by
  obtain ⟨c,hx,hz⟩ := scale_of_cross h
  refine ⟨c,?_,hx,hz⟩
  rintro rfl
  have zero : p.1=0 := by exact_mod_cast (show (p.1:ℚ)=0 by simpa using hx)
  have := r.1
  exact (by decide : (0:ZMod 16)≠1) (by simpa [zero] using this)

theorem denominator_zero_iff {k : ℚ} {p : Coord} {P : (curve k).Point}
    (h : Represents p P) : p.2=0 ↔ P=0 := by
  obtain ⟨c,hc,_,hz⟩ := h
  cases P with
  | zero => simp [←zero_def] at hz ⊢; exact_mod_cast hz
  | some x y H =>
    simp at hz ⊢
    intro z
    apply hc
    simpa [z] using hz.symm

private theorem cross_double {a b : ℤ} {k : ℚ} (K : (a:ℚ)^2=(b:ℚ)^2*k)
    {p : Coord} {P : (curve k).Point} (h : Cross p P) :
    Cross (double a b p) (P+P) := by
  obtain ⟨s,hx,hz⟩ := scale_of_cross h
  unfold Cross double
  dsimp only
  push_cast
  rw [hx,hz,K]
  linear_combination ((b:ℚ)^4*s^4)*double_xRep k P

private theorem cross_adjacent {a b : ℤ} {k : ℚ} (K : (a:ℚ)^2=(b:ℚ)^2*k)
    {p q : Coord} {P Q : (curve k).Point} (h : Cross p P) (j : Cross q Q)
    (diff : (P-Q).xRep=![1,1]) :
    Cross (addAdjacent a b p q) (P+Q) := by
  obtain ⟨s,hx,hz⟩ := scale_of_cross h
  obtain ⟨t,jx,jz⟩ := scale_of_cross j
  have H := sum_difference_xRep k P Q
  rw [diff] at H
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,mul_one] at H
  unfold Cross addAdjacent
  dsimp only
  push_cast
  rw [hx,hz,jx,jz,K]
  linear_combination ((b:ℚ)^4*s^2*t^2)*H

private theorem ladder_cross {a b : ℤ} (hb : b≠0) (P : (curve (coefficient a b)).Point)
    (seedX : P.xRep=![1,1]) (bits : List Bool) :
    Cross (ladder a b bits).1 (index bits • P) ∧
    Cross (ladder a b bits).2 ((index bits+1) • P) := by
  have bz : (b:ℚ)≠0 := by exact_mod_cast hb
  have K : (a:ℚ)^2=(b:ℚ)^2*coefficient a b := by unfold coefficient; field_simp [bz]
  induction bits with
  | nil => simp [ladder,index,Cross,seedX]
  | cons bit bits ih =>
    let n := index bits
    have d : (n•P-(n+1)•P).xRep=![1,1] := by
      rw [add_nsmul,one_nsmul,show n•P-(n•P+P) = -P by abel,xRep_neg,seedX]
    have l := cross_double K ih.1
    have r := cross_double K ih.2
    have s := cross_adjacent K ih.1 ih.2 d
    rw [←add_nsmul,show index bits+index bits=2*index bits by omega] at l
    rw [←add_nsmul,show (index bits+1)+(index bits+1)=2*index bits+1+1 by omega] at r
    rw [←add_nsmul,show index bits+(index bits+1)=2*index bits+1 by omega] at s
    cases bit
    · exact ⟨l,s⟩
    · exact ⟨s,r⟩

/-- Includes index zero, the point at infinity, either ordinate, and
any torsion multiples. No primitive coordinate choice is required. -/
theorem ladder_group {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (bits : List Bool) :
    Represents (ladder a b bits).1 (index bits • P) ∧
    Represents (ladder a b bits).2 ((index bits+1) • P) := by
  have bz : b≠0 := by obtain ⟨j,hj⟩ := hb; omega
  have h := ladder_cross bz P seedX bits
  have r := ladder_residues a b ha hb bits
  exact ⟨represents_of_residue h.1 r.1,represents_of_residue h.2 r.2⟩

theorem coefficient_ne_zero {a b : ℤ} (ab : a*b≠0) : coefficient a b≠0 := by
  apply pow_ne_zero
  exact div_ne_zero (by exact_mod_cast left_ne_zero_of_mul ab)
    (by exact_mod_cast right_ne_zero_of_mul ab)

/-- A rational ordinate satisfying the displayed square equation is the
only input needed to construct the seed on this elliptic curve. -/
theorem ladder_of_ordinate {a b : ℤ} (ha : 4∣a) (hb : Odd b) (ab : a*b≠0)
    (y : ℚ) (hy : y^2=1+coefficient a b) (bits : List Bool) :
    let P := seed (coefficient_ne_zero ab) y hy
    Represents (ladder a b bits).1 (index bits • P) ∧
    Represents (ladder a b bits).2 ((index bits+1) • P) :=
  ladder_group ha hb _ (seed_xRep _ y hy) bits

theorem index_bits (n : ℕ) : index n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => simp [index]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [index,ih,Nat.bit]

/-- A full rational lift of the abscissa of an actual group multiple
has index congruent to ±1 modulo eight. -/
theorem full_lift_multiple {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℕ)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (atPoint : (n•P).xRep=![x^2,1]) :
    n%8=1 ∨ n%8=7 := by
  obtain ⟨c,nz,cx,cz⟩ := (ladder_group ha hb P seedX n.bits).1
  rw [index_bits,atPoint] at cx cz
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at cx cz
  have finite : (ladder a b n.bits).1.2≠0 := by
    intro hz
    exact nz (by simpa [hz] using cz.symm)
  have value : x^2 = ((ladder a b n.bits).1.1:ℚ)/(ladder a b n.bits).1.2 := by
    rw [cx,cz]
    field_simp [nz]
  simpa only [index_bits] using full_lift_index ha hb n.bits h finite value

theorem full_lift_integer_multiple {a b : ℤ} (ha : 4∣a) (hb : Odd b)
    (P : (curve (coefficient a b)).Point) (seedX : P.xRep=![1,1]) (n : ℤ)
    {x : ℚ} (h : Conditions x ((a:ℚ)/b)) (atPoint : (n•P).xRep=![x^2,1]) :
    n%8=1 ∨ n%8=7 := by
  cases n with
  | ofNat m =>
    have H := full_lift_multiple ha hb P seedX m h (by simpa using atPoint)
    change (m:ℤ)%8=1 ∨ (m:ℤ)%8=7
    exact_mod_cast H
  | negSucc m =>
    have H := full_lift_multiple ha hb P seedX (m+1) h (by simpa [negSucc_zsmul] using atPoint)
    omega

#print axioms ladder_group
#print axioms ladder_of_ordinate
#print axioms denominator_zero_iff
#print axioms full_lift_multiple
#print axioms full_lift_integer_multiple

end MagicSquareCoupledAbscissa.SeedOrbit
