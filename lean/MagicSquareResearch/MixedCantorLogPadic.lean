import MagicSquareResearch.MixedCantorLogResidues
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral lifts in the two smooth charts and their first parameter changes. -/
namespace MagicSquareCenter.MixedCantorLog
open Polynomial
noncomputable section

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

def residue7 : Z₇ →+* ZMod 7 := PadicInt.toZMod
def residue49 : Z₇ →+* ZMod 49 := PadicInt.toZModPow 2

theorem residue_compatible (z : Z₇) : (ZMod.cast (residue49 z) : ZMod 7) = residue7 z := by
  have H : (PadicInt.toZModPow (p := 7) 1 : Z₇ →+* ZMod 7) = residue7 := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [residue7, PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, pow_one]
  rw [← H]
  exact PadicInt.cast_toZModPow (p := 7) 1 2 (by decide) z

theorem residue_eq_zero_iff_small (z : Z₇) : residue7 z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, residue7, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem exists_coefficient {q : ℚ} {m : ZMod 49} (h : CoefficientResidue q m) :
    ∃ z : Z₇, (z : Q₇) = (q : Q₇) ∧ residue49 z = m := by
  have H : IsUnit (q.den : Z₇) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr h.1)
  rcases H with ⟨den, hden⟩
  let z : Z₇ := (q.num : Z₇) * ↑den⁻¹
  have hz : z * (q.den : Z₇) = (q.num : Z₇) := by
    rw [← hden]
    simp [z, mul_assoc]
  refine ⟨z, ?_, ?_⟩
  · have eq := congrArg PadicInt.Coe.ringHom hz
    change (z : Q₇) * (q.den : Q₇) = (q.num : Q₇) at eq
    rw [← q.num_div_den]
    push_cast
    exact (eq_div_iff (by exact_mod_cast q.den_ne_zero)).mpr eq
  · have H49 : IsUnit ((q.den : ℕ) : ZMod 49) := by
      simpa only [map_natCast] using (show IsUnit (q.den : Z₇) from ⟨den, hden⟩).map residue49
    apply H49.mul_right_cancel
    simpa only [map_mul, map_natCast, map_intCast, h.2] using congrArg residue49 hz

private theorem eval_residue (a b x : Z₇) :
    residue49 (x^2+b*x+a) = (residue49 x)^2+residue49 b*residue49 x+residue49 a := by
  simp only [map_pow, map_add, map_mul]

private theorem hensel_quad {a b : Z₇} {n : ℕ}
    (root : (n : ZMod 7)^2+residue7 b*n+residue7 a=0)
    (simple : 2*(n : ZMod 7)+residue7 b≠0) :
    ∃ x : Z₇, x^2+b*x+a=0 ∧ residue7 x=n := by
  let F : Z₇[X] := X^2+C b*X+C a
  have at_x (x : Z₇) : F.aeval x=x^2+b*x+a := by simp [F]
  have at_d : F.derivative.aeval (n : Z₇) = 2*(n : Z₇)+b := by
    simp [F, derivative_mul]
    ring_nf
    simp
  have small : ‖F.aeval (n : Z₇)‖<1 := by
    apply (residue_eq_zero_iff_small _).mp
    rw [at_x]
    simpa only [map_add, map_mul, map_pow, map_natCast] using root
  have unit : ‖F.derivative.aeval (n : Z₇)‖=1 := by
    have nonzero : residue7 (F.derivative.aeval (n : Z₇)) ≠ 0 := by
      rw [at_d]
      simpa only [map_add, map_mul, map_natCast, map_ofNat] using simple
    exact le_antisymm (F.derivative.aeval (n : Z₇)).property
      (le_of_not_gt (fun h => nonzero ((residue_eq_zero_iff_small _).mpr h)))
  obtain ⟨x, hx, distance, _⟩ := hensels_lemma (p := 7)
    (show ‖F.aeval (n : Z₇)‖ < ‖F.derivative.aeval (n : Z₇)‖^2 by
      rwa [unit, one_pow])
  refine ⟨x, (at_x x) ▸ hx, ?_⟩
  have H := (residue_eq_zero_iff_small (x-(n:Z₇))).mpr (by simpa only [unit] using distance)
  simpa only [map_sub, map_natCast, sub_eq_zero] using H

theorem model_derivative (x : Z₇) :
    (poly ([0,1,80,126,-16,1] : List Z₇)).derivative.eval x = modelDerivative x := by
  simp only [poly, modelDerivative, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_zero, eval_add, eval_mul, eval_C, eval_X, eval_zero, eval_one]
  ring

private theorem quad_point {a b c d : ℚ} (valid : Valid (quad a b c d))
    {A B C D x : Z₇}
    (ha : (A : Q₇) = (a : Q₇)) (hb : (B : Q₇) = (b : Q₇))
    (hc : (C : Q₇) = (c : Q₇)) (hd : (D : Q₇) = (d : Q₇))
    (hx : x^2+B*x+A=0) :
    (D*x+C)^2 = model x := by
  let f : ℚ →+* Q₇ := Rat.castHom Q₇
  let e := eval₂RingHom f (x : Q₇)
  obtain ⟨k, hk⟩ := valid.2.2.2.2
  have xq : (x : Q₇)^2+(b : Q₇)*(x : Q₇)+(a : Q₇)=0 := by
    have t := congrArg PadicInt.Coe.ringHom hx
    change ((x^2+B*x+A : Z₇) : Q₇)=((0 : Z₇) : Q₇) at t
    simpa only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_zero, hb, ha] using t
  have eu : e (quad a b c d).u = 0 := by
    change eval₂ f (x:Q₇) (poly [a,b,1]) = 0
    simp only [poly, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero]
    change (a:Q₇)+(x:Q₇)*((b:Q₇)+(x:Q₇)*(1+(x:Q₇)*0))=0
    linear_combination xq
  have ev : e (quad a b c d).v = (d : Q₇)*(x : Q₇)+(c : Q₇) := by
    change eval₂ f (x:Q₇) (poly [c,d]) = _
    simp only [poly, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero]
    change (c:Q₇)+(x:Q₇)*((d:Q₇)+(x:Q₇)*0)=_
    ring
  have eg : e curve = model (x : Q₇) := by
    change eval₂ f (x:Q₇) (poly [0,1,80,126,-16,1]) = _
    simp only [poly, model, eval₂_add, eval₂_mul, eval₂_X, eval₂_zero, eval₂_one,
      eval₂_ofNat, eval₂_neg, map_zero, map_one, map_ofNat, map_neg]
    ring
  have eq := congrArg e hk
  rw [map_sub, map_pow, map_mul, eg, eu, ev, zero_mul, sub_eq_zero] at eq
  apply Subtype.ext
  change ((D : Q₇)*(x : Q₇)+(C : Q₇))^2 = model (x : Q₇)
  rw [hd,hc]
  exact eq.symm

/-- Endpoints on the specified algebraic chart over the integers at seven.
The four coefficients lift the original rational chart exactly. -/
structure LocalPair (chart : Chart) (x₄ y₄ x₂ y₂ : ZMod 49) where
  a : Z₇
  b : Z₇
  c : Z₇
  d : Z₇
  u_chart : chart.u.map (Rat.castHom Q₇) =
    poly [(a : Q₇), (b : Q₇), 1]
  v_chart : chart.v.map (Rat.castHom Q₇) =
    poly [(c : Q₇), (d : Q₇)]
  xOrd : Z₇
  xBranch : Z₇
  rootOrd : xOrd^2+b*xOrd+a=0
  rootBranch : xBranch^2+b*xBranch+a=0
  onCurveOrd : (d*xOrd+c)^2 = model xOrd
  onCurveBranch : (d*xBranch+c)^2 = model xBranch
  xOrd_residue : residue49 xOrd = x₄
  yOrd_residue : residue49 (d*xOrd+c) = y₄
  xBranch_residue : residue49 xBranch = x₂
  yBranch_residue : residue49 (d*xBranch+c) = y₂

private theorem makeLocalPair {a b c d : ℚ} {A B C D x₄ y₄ x₂ y₂ : ZMod 49}
    (valid : Valid (quad a b c d))
    (ha : CoefficientResidue a A) (hb : CoefficientResidue b B)
    (hc : CoefficientResidue c C) (hd : CoefficientResidue d D)
    (root₄ : (4 : ZMod 7)^2+ZMod.cast B*4+ZMod.cast A=0)
    (root₂ : (2 : ZMod 7)^2+ZMod.cast B*2+ZMod.cast A=0)
    (simple₄ : 2*(4 : ZMod 7)+ZMod.cast B≠0)
    (simple₂ : 2*(2 : ZMod 7)+ZMod.cast B≠0)
    (lift₄ : ∀ x : ZMod 49, x^2+B*x+A=0 → (ZMod.cast x : ZMod 7)=4 → x=x₄)
    (lift₂ : ∀ x : ZMod 49, x^2+B*x+A=0 → (ZMod.cast x : ZMod 7)=2 → x=x₂)
    (val₄ : D*x₄+C=y₄) (val₂ : D*x₂+C=y₂) :
    Nonempty (LocalPair (quad a b c d) x₄ y₄ x₂ y₂) := by
  obtain ⟨az, aQ, a49⟩ := exists_coefficient ha
  obtain ⟨bz, bQ, b49⟩ := exists_coefficient hb
  obtain ⟨cz, cQ, c49⟩ := exists_coefficient hc
  obtain ⟨dz, dQ, d49⟩ := exists_coefficient hd
  have a7 : residue7 az = (ZMod.cast A : ZMod 7) := by rw [←residue_compatible, a49]
  have b7 : residue7 bz = (ZMod.cast B : ZMod 7) := by rw [←residue_compatible, b49]
  obtain ⟨r, hr, r7⟩ := hensel_quad (a := az) (b := bz) (n := 4)
    (by simpa only [a7,b7,Nat.cast_ofNat] using root₄) (by simpa only [b7,Nat.cast_ofNat] using simple₄)
  obtain ⟨s, hs, s7⟩ := hensel_quad (a := az) (b := bz) (n := 2)
    (by simpa only [a7,b7,Nat.cast_ofNat] using root₂) (by simpa only [b7,Nat.cast_ofNat] using simple₂)
  have root49 {x : Z₇} (h : x^2+bz*x+az=0) :
      (residue49 x)^2+B*(residue49 x)+A=0 := by
    simpa only [eval_residue, a49, b49, map_zero] using congrArg residue49 h
  have r49 : residue49 r=x₄ := lift₄ _ (root49 hr) (by simpa only [residue_compatible,Nat.cast_ofNat] using r7)
  have s49 : residue49 s=x₂ := lift₂ _ (root49 hs) (by simpa only [residue_compatible,Nat.cast_ofNat] using s7)
  refine ⟨⟨az,bz,cz,dz,?_,?_,r,s,hr,hs,quad_point valid aQ bQ cQ dQ hr,
    quad_point valid aQ bQ cQ dQ hs,r49,?_,s49,?_⟩⟩
  · simp [quad, poly, aQ, bQ]
  · simp [quad, poly, cQ, dQ]
  · simpa only [map_add,map_mul,d49,r49,c49] using val₄
  · simpa only [map_add,map_mul,d49,s49,c49] using val₂

theorem seed_pair : Nonempty (LocalPair seed 32 16 23 14) := by
  obtain ⟨a,b,c,d⟩ := seed_coefficients
  exact makeLocalPair seed_valid a b c d (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun x => (root_residues x).1) (fun x => (root_residues x).2.1)
    endpoint_values.1 endpoint_values.2.1

theorem eleven_pair : Nonempty (LocalPair eleven 39 44 23 7) := by
  obtain ⟨a,b,c,d⟩ := eleven_coefficients
  exact makeLocalPair eleven_valid a b c d (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (fun x => (root_residues x).2.2.1) (fun x => (root_residues x).2.2.2)
    endpoint_values.2.2.1 endpoint_values.2.2.2

private theorem parameter_change {z : Z₇} {d : ℤ} (h : residue49 z = 7*(d : ZMod 49)) :
    ∃ q : Z₇, z=7*q ∧ residue7 q=(d : ZMod 7) := by
  have H : z-7*(d:Z₇) ∈ RingHom.ker residue49 := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_ofNat, map_intCast, h, sub_self]
  rw [residue49, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at H
  obtain ⟨k, hk⟩ := H
  refine ⟨(d:Z₇)+7*k, ?_, ?_⟩
  · linear_combination hk
  · rw [map_add, map_mul, map_ofNat, map_intCast, show (7:ZMod 7)=0 by decide, zero_mul, add_zero]

theorem local_changes (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    ∃ ord branch : Z₇,
      Q.xOrd-P.xOrd=7*ord ∧
      (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)=7*branch ∧
      residue7 ord=1 ∧ residue7 branch=(-1 : ZMod 7) := by
  obtain ⟨ord, hOrd, rOrd⟩ := parameter_change (d := 1) (z := Q.xOrd-P.xOrd) (by
    simpa only [map_sub, Q.xOrd_residue, P.xOrd_residue, Int.cast_one] using first_changes.1)
  obtain ⟨branch, hBranch, rBranch⟩ := parameter_change (d := -1)
    (z := (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)) (by
      simpa only [map_sub, Q.yBranch_residue, P.yBranch_residue, Int.cast_neg, Int.cast_one] using first_changes.2)
  exact ⟨ord,branch,hOrd,hBranch,by simpa using rOrd,by simpa using rBranch⟩

#print axioms model_derivative
#print axioms seed_pair
#print axioms eleven_pair
#print axioms local_changes

end
end MagicSquareCenter.MixedCantorLog

