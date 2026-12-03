import MagicSquareResearch.MixedDyadicSquareclassIntegral

/-! A square unit modulo 8 lifts in the integral quadratic algebra. -/
namespace MagicSquareCenter.MixedDyadicSquareclass
open MixedDyadicDivisors Polynomial
open scoped QuadraticAlgebra
noncomputable section

theorem unit_of_odd {w : O} (h : red w≠0) : IsUnit w := by
  by_contra nu
  apply h
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]
  exact nu

private theorem near_square {m : O} (w : B m) : IsSquare (1+8*w) := by
  let a := w.re
  let b := w.im
  let c := -m*b^2
  -- With t=c+z-1 the reduced equation is z-1=0 modulo 2.
  let U : O[X] := C c+X-1
  let P : O[X] := U*(1+8*C a+16*U)-C c
  have E (z : O) : P.eval z=(c+z-1)*(1+8*a+16*(c+z-1))-c := by simp [P,U]
  have two : (2:ZMod 2)=0 := by decide
  have eight : (8:ZMod 2)=0 := by decide
  have sixteen : (16:ZMod 2)=0 := by decide
  obtain ⟨z,H,_⟩ := lift_one P
    (by rw [E]; simp [map_ofNat,eight,sixteen])
    (by simp [P,U,derivative_mul,map_ofNat,eight,sixteen])
  let t := c+z-1
  have T : t*(1+8*a+16*t)= -m*b^2 := sub_eq_zero.mp (E z ▸ H)
  obtain ⟨u,Y⟩ := square_one_eight (a+2*t)
  have Y' : u^2=1+8*a+16*t := by linear_combination Y
  have odd : red u≠0 := by
    intro N
    have H := congrArg red Y
    simp [map_ofNat,eight,N] at H
  obtain ⟨v,V⟩ := isUnit_iff_exists_inv.mp (unit_of_odd odd)
  have C₀ : (u*v)^2=1 := by rw [V,one_pow]
  have tt : t*u^2= -m*b^2 := by rw [Y',T]
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨⟨u,4*b*v⟩,?_⟩
  ext
  · simp [pow_two]
    change 1+8*a=_
    linear_combination -Y' - 16*v^2*tt + 16*t*C₀
  · simp [pow_two]
    change 8*b=_
    linear_combination -8*b*V

private theorem unit_if_residue {x : O} (U : IsUnit (mod8 x)) : IsUnit x := by
  apply unit_of_odd
  intro h
  have d : 2∣x := by
    apply (PadicInt.norm_lt_one_iff_dvd x).mp
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits] at h
    exact h
  obtain ⟨w,W⟩ := d
  rw [W,map_mul,map_ofNat] at U
  exact (by decide : ¬IsUnit (2:ZMod 8)) (isUnit_of_mul_isUnit_left U)

theorem square_lifts {m : O} (x : B m) (S : IsSquare (base mod8 m x))
    (U : IsUnit (base mod8 m x)) : IsSquare (base inc m x) := by
  obtain ⟨r,R⟩ := S.exists_sq
  let t : B m := ⟨r.re.val,r.im.val⟩
  have redt : base mod8 m t=r := by ext <;> simp [base,t]
  have liftEq : base mod8 m x=base mod8 m (t^2) := by rw [map_pow,redt,R]
  have unit : IsUnit t := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    apply unit_if_residue
    have rU : IsUnit r := isUnit_of_mul_isUnit_left (by simpa only [R,pow_two] using U)
    have N := rU.map QuadraticAlgebra.norm
    rw [←redt] at N
    simpa [QuadraticAlgebra.norm_def,base,map_sub,map_mul,map_add] using N
  obtain ⟨s,S'⟩ := isUnit_iff_exists_inv.mp unit
  obtain ⟨u,A⟩ := res_dvd (n:=3) (a:=x.re) (b:=(t^2).re) (congrArg QuadraticAlgebra.re liftEq)
  obtain ⟨v,B'⟩ := res_dvd (n:=3) (a:=x.im) (b:=(t^2).im) (congrArg QuadraticAlgebra.im liftEq)
  let d : B m := ⟨u,v⟩
  have D : x=t^2+8*d := by
    ext
    · change x.re=(t^2).re+_ ; simp [d]; linear_combination A
    · change x.im=(t^2).im+_ ; simp [d]; linear_combination B'
  have eq : x=t^2*(1+8*(s^2*d)) := by
    rw [D]
    have K : (t*s)^2=1 := by rw [S',one_pow]
    linear_combination -8*d*K
  rw [eq,map_mul,map_pow]
  exact (IsSquare.sq _).mul ((near_square (s^2*d)).map (base inc m))

#print axioms square_lifts
end
end MagicSquareCenter.MixedDyadicSquareclass
