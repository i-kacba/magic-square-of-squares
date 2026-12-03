import MagicSquareResearch.Edge01AbelPoint
import Mathlib.NumberTheory.Padics.Hensel

/-! Hensel splitting of the translated 01 anchor chart. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk Polynomial
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
abbrev residue1849 : O →+* ZMod (43^2) := PadicInt.toZModPow 2

theorem residue_compatible (z : O) : (ZMod.cast (residue1849 z) : ZMod 43)=reduce43 z := by
  have E : (PadicInt.toZModPow (p:=43) 1 : O →+* ZMod 43)=reduce43 := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZModPow,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,pow_one]
  rw [←E]
  exact PadicInt.cast_toZModPow (p:=43) 1 2 (by decide) z

private theorem residue_eq_zero_iff_small (z : O) : reduce43 z=0 ↔ ‖z‖<1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

private theorem root_of_residue {a b t : O}
    (root : residue1849 (t^2+b*t+a)=0) (simple : reduce43 (2*t+b)≠0) :
    ∃ z : O, z^2+b*z+a=0 ∧ reduce43 z=reduce43 t ∧ residue1849 z=residue1849 t := by
  let F : O[X] := X^2+C b*X+C a
  have value (w : O) : F.aeval w=w^2+b*w+a := by simp [F]
  have der : F.derivative.aeval t=2*t+b := by
    norm_num [F,derivative_mul]
  have H0 : reduce43 (F.aeval t)=0 := by
    rw [value,←residue_compatible,root]
    decide
  have H1 : ‖F.derivative.aeval t‖=1 := by
    rw [der]
    exact PadicInt.isUnit_iff.mp (unit_of_residue simple)
  obtain ⟨z,hz,small,_,_⟩ := hensels_lemma (p:=43)
    (show ‖F.aeval t‖ < ‖F.derivative.aeval t‖^2 by
      rw [H1,one_pow]
      exact (residue_eq_zero_iff_small _).mp H0)
  rw [value] at hz
  have redz : reduce43 z=reduce43 t := by
    have H := (residue_eq_zero_iff_small (z-t)).mpr (by rwa [H1] at small)
    simpa only [map_sub,sub_eq_zero] using H
  have ut : IsUnit (z+t+b) := by
    apply unit_of_residue
    simpa only [map_add,map_mul,map_ofNat,redz,two_mul] using simple
  have E : (z-t)*(z+t+b)=-(t^2+b*t+a) := by linear_combination hz
  have Er := congrArg residue1849 E
  simp only [map_mul,map_sub,map_neg,root,neg_zero] at Er
  refine ⟨z,hz,redz,sub_eq_zero.mp ?_⟩
  apply (ut.map residue1849).mul_right_cancel
  simpa only [zero_mul] using Er

private theorem parameter_change {z : O} {d : ℕ}
    (h : residue1849 z=43*(d : ZMod (43^2))) :
    ∃ q : O, z=43*q ∧ reduce43 q=(d:ZMod 43) := by
  have E : z-43*(d:O) ∈ RingHom.ker residue1849 := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_ofNat,map_natCast,h,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at E
  obtain ⟨k,hk⟩ := E
  refine ⟨(d:O)+43*k,?_,?_⟩
  · linear_combination hk
  · rw [map_add,map_mul,map_ofNat,map_natCast,show (43:ZMod 43)=0 by decide,zero_mul,add_zero]

/-- Endpoints of the actual integral Mumford equations with the certified
coefficients modulo 43². The branch chart uses the ordinate as parameter. -/
theorem translated_anchor_points {a b c d : O}
    (ha : residue1849 a=0) (hb : residue1849 b=85)
    (hc : residue1849 c=1118) (hd : residue1849 d=1551)
    (valid : X^2+C b*X+C a ∣ curvePolynomial O-(C d*X+C c)^2) :
    ∃ x y z w tOrd tBranch : O,
      y=d*x+c ∧ w=d*z+c ∧
      y^2=(curvePolynomial O).eval x ∧ w^2=(curvePolynomial O).eval z ∧
      residue1849 x=1764 ∧ residue1849 y=562 ∧
      residue1849 z=0 ∧ residue1849 w=1118 ∧
      x-1=43*tOrd ∧ w=43*tBranch ∧
      reduce43 tOrd=41 ∧ reduce43 tBranch=26 ∧
      x^2+b*x+a=0 ∧ z^2+b*z+a=0 := by
  have b43 : reduce43 b=(85:ZMod 43) := by
    rw [←residue_compatible,hb]
    decide +kernel
  obtain ⟨x,hx,_,rx⟩ := root_of_residue (a:=a) (b:=b) (t:=(1764:O))
    (by rw [map_add,map_add,map_mul,map_pow,ha,hb,map_ofNat]; decide +kernel)
    (by rw [map_add,map_mul,map_ofNat,map_ofNat,b43]; decide +kernel)
  obtain ⟨z,hz,_,rz⟩ := root_of_residue (a:=a) (b:=b) (t:=(0:O))
    (by simp [ha])
    (by simpa [b43] using (show (85:ZMod 43)≠0 by decide))
  have rx' : residue1849 x=1764 := by simpa only [map_ofNat] using rx
  have rz' : residue1849 z=0 := by simpa only [map_zero] using rz
  let y := d*x+c
  let w := d*z+c
  have ry : residue1849 y=562 := by
    rw [show y=d*x+c by rfl,map_add,map_mul,hd,rx',hc]
    decide +kernel
  have rw' : residue1849 w=1118 := by
    rw [show w=d*z+c by rfl,map_add,map_mul,hd,rz',hc]
    decide +kernel
  have onCurve (v : O) (vr : v^2+b*v+a=0) :
      (d*v+c)^2=(curvePolynomial O).eval v := by
    obtain ⟨Q,hQ⟩ := valid
    have E := congrArg (evalRingHom v) hQ
    change (curvePolynomial O-(C d*X+C c)^2).eval v =
      ((X^2+C b*X+C a)*Q).eval v at E
    simp only [eval_sub,eval_mul,eval_pow,eval_add,eval_X,eval_C,vr,zero_mul] at E
    exact (sub_eq_zero.mp E).symm
  obtain ⟨e,he,re⟩ := parameter_change (d:=41) (z:=x-1)
    (by rw [map_sub,map_one,rx']; decide +kernel)
  obtain ⟨f,hf,rf⟩ := parameter_change (d:=26) (z:=w) (by rw [rw']; decide +kernel)
  exact ⟨x,y,z,w,e,f,rfl,rfl,onCurve x hx,onCurve z hz,rx',ry,rz',rw',he,hf,re,rf,hx,hz⟩

#print axioms translated_anchor_points

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

