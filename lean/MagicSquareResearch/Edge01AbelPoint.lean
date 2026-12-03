import MagicSquareResearch.Edge01SquareDiskForms

/-! Specialization of the original rational point to an ordinary disk of 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk
open Polynomial
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

abbrev reduce43 : O →+* ZMod 43 := PadicInt.toZMod

theorem unit_of_residue {t : O} (h : reduce43 t ≠ 0) : IsUnit t := by
  have E : reduce43 t = 0 ↔ ‖t‖<1 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]
  exact PadicInt.isUnit_iff.mpr (le_antisymm t.property (le_of_not_gt (fun z => h (E.mpr z))))

theorem eval_curvePolynomial {R : Type*} [CommRing R] (x : R) :
    (curvePolynomial R).eval x=3*x*(21-20*x^2)*(80-77*x^2) := by
  simp only [curvePolynomial, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat]

theorem quotient_polynomial (x : ℚ) :
    EdgeGenusTwo.quintic (EdgeGenusTwo.models 0) x=(curvePolynomial ℚ).eval x := by
  rw [eval_curvePolynomial]
  change 3*x*((-20)*x^2+21)*((-77)*x^2+80) = _
  ring

/-- All the local data refer to the displayed rational point, including its
ordinate. The sign fixes its sheet in the ordinary disk. -/
theorem integral_point {n d : ℤ} {y : ℚ}
    (hd : (d : ZMod 43) ≠ 0) (hx : (n : ZMod 43)^2=(d : ZMod 43)^2)
    (hy : y^2=EdgeGenusTwo.quintic (EdgeGenusTwo.models 0) (((n:ℚ)/(d:ℚ))^2)) :
    ∃ (x v : O) (s : ℤ),
      (x:K)=(((n:K)/(d:K))^2) ∧ (v:K)=(y:K) ∧
      v^2=(curvePolynomial O).eval x ∧ reduce43 x=1 ∧
      (s=3 ∨ s= -3) ∧ reduce43 v=(s:ZMod 43) ∧
      IsUnit ((s:O)+v) ∧ ((x-1:O):K)=parameter n d := by
  have dunit : IsUnit (d:O) := unit_of_residue (by simpa only [map_intCast] using hd)
  obtain ⟨D,hD⟩ := dunit
  let x : O := ((n:O)*(↑D⁻¹:O))^2
  have clear : x*(d:O)^2=(n:O)^2 := by
    rw [←hD,show x=((n:O)*(↑D⁻¹:O))^2 by rfl,←mul_pow,mul_assoc]
    simp
  have dn : (d:K) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (fun z => hd (by simp [z]))
  have coex : (x:K)=((n:K)/(d:K))^2 := by
    have H := congrArg PadicInt.Coe.ringHom clear
    change (x:K)*(d:K)^2=(n:K)^2 at H
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 2 dn)).mpr H
  have rx : reduce43 x=1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    simpa only [map_mul,map_pow,map_intCast,one_mul,hx] using congrArg reduce43 clear
  have eqY : (y:K)^2=((curvePolynomial O).eval x:O) := by
    rw [quotient_polynomial,eval_curvePolynomial] at hy
    change (y:K)^2=PadicInt.Coe.ringHom ((curvePolynomial O).eval x)
    simp only [eval_curvePolynomial,map_mul,map_sub,map_pow,map_ofNat]
    change (y:K)^2=3*(x:K)*(21-20*(x:K)^2)*(80-77*(x:K)^2)
    rw [coex]
    exact_mod_cast hy
  have bound : ‖(y:K)‖≤1 := by
    have H : ‖(y:K)‖^2≤1 := by
      rw [←norm_pow,eqY]
      exact ((curvePolynomial O).eval x).property
    by_contra! h
    have pos : 0 < ‖(y:K)‖ := by linarith
    have e := mul_lt_mul_of_pos_left h pos
    nlinarith only [H,e,h]
  let v : O := ⟨(y:K),bound⟩
  have Yeq : v^2=(curvePolynomial O).eval x := by
    apply Subtype.ext
    change ((v^2:O):K)=_
    rw [PadicInt.coe_pow]
    exact eqY
  have vy : (reduce43 v)^2=(3:ZMod 43)^2 := by
    have H := congrArg reduce43 Yeq
    simp only [eval_curvePolynomial,map_pow,map_mul,map_sub,map_ofNat,rx] at H
    exact H.trans (by decide +kernel)
  have param : ((x-1:O):K)=parameter n d := by
    rw [PadicInt.coe_sub,PadicInt.coe_one,coex]
    rfl
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp vy
  · have E : IsUnit ((3:O)+v) := by
      apply unit_of_residue
      rw [map_add,map_ofNat,h]
      decide +kernel
    exact ⟨x,v,3,coex,rfl,Yeq,rx,Or.inl rfl,by simpa only [Int.cast_ofNat] using h,E,param⟩
  · have E : IsUnit ((-3:O)+v) := by
      apply unit_of_residue
      rw [map_add,map_neg,map_ofNat,h]
      decide +kernel
    exact ⟨x,v,-3,coex,rfl,Yeq,rx,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_ofNat] using h,E,param⟩

#print axioms integral_point

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

