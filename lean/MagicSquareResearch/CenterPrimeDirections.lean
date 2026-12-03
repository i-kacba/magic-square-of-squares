import MagicSquareResearch.CenterPrimeTrace
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! Exact number of projective directions with four nonzero square offsets
at a split prime divisor of the center root. -/
namespace MagicSquareCenter.PrimeSlopes
open Finset

abbrev char (p : ℕ) [Fact p.Prime] := quadraticChar (ZMod p)

def UnitDirection {p : ℕ} [Fact p.Prime] (t : ZMod p) : Prop :=
  char p t=1 ∧ char p (t-1)=1 ∧ char p (t+1)=1

open Classical in
noncomputable def directionCount (p : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact (univ.filter (UnitDirection (p:=p))).card

private theorem pair_sum {p : ℕ} [Fact p.Prime] (odd : ringChar (ZMod p) ≠ 2)
    (split : char p (-1) = 1) {a b : ZMod p} (ne : a ≠ b) :
    ∑ x : ZMod p, char p (x-a)*char p (x-b) = -1 := by
  let c := b-a
  have cn : c ≠ 0 := sub_ne_zero.mpr ne.symm
  let e := (Equiv.mulLeft₀ c cn).trans (Equiv.addRight a)
  have changeVar := e.sum_comp (fun x => char p (x-a)*char p (x-b))
  have J := jacobiSum_nontrivial_inv (quadraticChar_ne_one odd)
  rw [(quadraticChar_isQuadratic (ZMod p)).inv] at J
  change (∑ x : ZMod p, char p x * char p (1-x)) = -char p (-1) at J
  rw [←changeVar,←split,←J]
  apply sum_congr rfl
  intro x _
  change char p (c*x+a-a)*char p (c*x+a-b)=_
  rw [add_sub_cancel_right,show c*x+a-b = (-1)*c*(1-x) by dsimp [c]; ring]
  simp only [map_mul,split,one_mul]
  have z := quadraticChar_sq_one cn
  change (char p c)^2=1 at z
  linear_combination char p x*char p (1-x)*z

open Classical in
private theorem weighted {p : ℕ} [Fact p.Prime] (odd : ringChar (ZMod p) ≠ 2)
    (split : char p (-1)=1) (t : ZMod p) :
    (1+char p t)*(1+char p (t-1))*(1+char p (t+1)) =
    (if UnitDirection t then 8 else 0) + (if t=0 then 4 else 0) +
    (if t=1 then 2*(1+char p 2) else 0) + (if t= -1 then 2*(1+char p 2) else 0) := by
  classical
  have h2 := Ring.neg_one_ne_one_of_char_ne_two odd
  have hn : char p (-2) = char p 2 := by rw [show (-2 : ZMod p) = (-1)*2 by ring,map_mul,split,one_mul]
  by_cases z : t=0
  · subst t
    simp [UnitDirection,split,char]
  by_cases o : t=1
  · subst t
    simp [UnitDirection,show (1:ZMod p)+1=2 by ring,h2.symm,char]
  by_cases m : t= -1
  · subst t
    have zc : char p 0=0 := quadraticChar_zero
    simp [UnitDirection,split,show (-1:ZMod p)-1= -2 by ring,hn,zc,h2]
  have z1 : t-1 ≠ 0 := sub_ne_zero.mpr o
  have z2 : t+1 ≠ 0 := by intro H; exact m (eq_neg_of_add_eq_zero_left H)
  rcases quadraticChar_dichotomy z with h|h <;>
    rcases quadraticChar_dichotomy z1 with h1|h1 <;> rcases quadraticChar_dichotomy z2 with h2'|h2' <;>
    simp_all [UnitDirection,char]

/-- Every solution is counted once by the ratio of the two corner offsets.
The cubic sum on the right is the affine point count of y²=x³−x minus p. -/
theorem count_identity {p : ℕ} [Fact p.Prime] (hp : p%4=1) :
    8*(directionCount p : ℤ) = (p:ℤ)-11-4*char p 2 +
      ∑ t : ZMod p, char p (t*(t-1)*(t+1)) := by
  classical
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have split : char p (-1)=1 := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  have sum0 := quadraticChar_sum_zero odd
  change (∑ t : ZMod p, char p t)=0 at sum0
  have m1 := Equiv.sum_comp (Equiv.addRight (-1:ZMod p)) (fun t => char p t)
  have p1 := Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun t => char p t)
  simp only [Equiv.coe_addRight,←sub_eq_add_neg, sum0] at m1
  simp only [Equiv.coe_addRight,sum0] at p1
  have h01 := pair_sum odd split (a:=0) (b:=1) zero_ne_one
  have h02 := pair_sum odd split (a:=0) (b:= -1) (neg_ne_zero.mpr one_ne_zero).symm
  have h12 := pair_sum odd split (a:=1) (b:= -1) (Ring.neg_one_ne_one_of_char_ne_two odd).symm
  simp only [sub_zero,sub_neg_eq_add] at h01 h02 h12
  let W := fun t : ZMod p => (1+char p t)*(1+char p (t-1))*(1+char p (t+1))
  have L : ∑ t : ZMod p, W t = (p:ℤ)-3 + ∑ t : ZMod p, char p (t*(t-1)*(t+1)) := by
    have expansion (t : ZMod p) : W t =
        1 + char p t + char p (t-1) + char p (t+1)
        + char p t*char p (t-1) + char p t*char p (t+1) + char p (t-1)*char p (t+1)
        + char p (t*(t-1)*(t+1)) := by simp only [W,map_mul]; ring
    simp only [expansion, sum_add_distrib, sum0,m1,p1,h01,h02,h12,sum_const,card_univ,
      ZMod.card,nsmul_eq_mul,mul_one]
    ring
  have R := Finset.sum_congr (s₁:=univ) rfl (fun (t : ZMod p) _ => weighted odd split t)
  change ∑ t : ZMod p, W t = _ at R
  rw [L] at R
  simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true] at R
  have cnt : (∑ t : ZMod p, if UnitDirection t then (8:ℤ) else 0) = (directionCount p:ℤ)*8 := by
    rw [← Finset.sum_filter]; simp [directionCount]
  rw [cnt] at R
  linarith only [R]

theorem char_one_iff {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    char p x=1 ↔ x≠0 ∧ IsSquare x := by
  by_cases z : x=0
  · simp [z,char]
  · exact ⟨fun h => ⟨z,(quadraticChar_one_iff_isSquare z).mp h⟩, fun h => (quadraticChar_one_iff_isSquare z).mpr h.2⟩

theorem exists_unit_direction {p : ℕ} [Fact p.Prime] (hp : p%4=1) (large : 29≤p) :
    ∃ t : ZMod p, UnitDirection t := by
  classical
  by_contra! h
  have zero : directionCount p=0 := by
    simp [directionCount, Finset.filter_false_of_mem (fun t _ => h t)]
  have count := count_identity hp
  rw [zero,Nat.cast_zero,mul_zero] at count
  have bound := cubic_bound hp
  let S := ∑ t : ZMod p, char p (t*(t-1)*(t+1))
  change 0 = (p:ℤ)-11-4*char p 2+S at count
  change S^2≤4*(p:ℤ) at bound
  have h2 : (2:ZMod p)≠0 := by
    apply Ring.two_ne_zero
    rw [ZMod.ringChar_zmod_n]
    omega
  have le : char p 2≤1 := by rcases quadraticChar_dichotomy h2 with c|c <;> change char p 2=_ at c <;> omega
  have hle : (p:ℤ)-15 ≤ -S := by omega
  have sq := mul_self_le_mul_self (show (0:ℤ)≤p-15 by omega) hle
  have big : (29:ℤ)≤p := by exact_mod_cast large
  nlinarith only [sq,bound,big,sq_nonneg ((p:ℤ)-29)]

#print axioms char_one_iff
#print axioms exists_unit_direction
#print axioms count_identity
end MagicSquareCenter.PrimeSlopes
