import MagicSquareResearch.ThreePrimeResidualLayout

namespace ThreePrimeResidual

def ECE (t : Bool) (a b c : G) : Prop :=
  Layout (offset (c0 a b c)) (offset (c1 a b c)) (offset (e2 t a b c)) (offset (e3 a b c))

theorem pm_symm {R : Type*} [Ring R] {x y : R} (h : PM x y) : PM y x := by unfold PM at *; grind
theorem pm_neg {R : Type*} [Ring R] {x y : R} (h : PM (-x) y) : PM x y := by unfold PM at *; grind

macro "columns" : tactic => `(tactic|
  simp only [diff,c0,c1,e2,e3, Bool.false_eq_true,if_false,if_true,star_mul,star_pow,star_star,
    map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

theorem corner_phase {s : ℕ} {a b c : G} (t : Bool) (h : ECE t a b c)
    (C : Component s b) (ua : IsUnit (C.f a)) (uA : IsUnit (C.f (star a)))
    (uc : IsUnit (C.f c)) (uC : IsUnit (C.f (star c))) :
    PM (C.f (a^4)) (C.f (star (a^4))) := by
  let f := C.f
  have n2 : f b^2=0 := C.kill
  have n4 : f b^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (c0 a b c)=0 := by columns; simp [n2]
  have hits := corner_zero (layout_diff h f) zero
  have H := pm_square_product hits.1 hits.2
  have ub : IsUnit (f (star b)) := C.other
  change PM (f (a^4)) (f (star (a^4)))
  rw [star_pow,map_pow,map_pow]
  cases t
  · let K := f a^4 * f (star a)^8 * f (star b)^8 * f c^4 * f (star c)^4
    have unit : IsUnit K := ((((ua.pow 4).mul (uA.pow 8)).mul (ub.pow 8)).mul (uc.pow 4)).mul (uC.pow 4)
    apply pm_cancel unit
    apply pm_neg
    convert H using 1 <;> dsimp only [K] <;> columns <;> simp only [n4,zero_mul,mul_zero,sub_zero,zero_sub] <;> ring
  · let K := f a^8 * f (star a)^4 * f (star b)^8 * f c^4 * f (star c)^4
    have unit : IsUnit K := ((((ua.pow 8).mul (uA.pow 4)).mul (ub.pow 8)).mul (uc.pow 4)).mul (uC.pow 4)
    apply pm_symm
    apply pm_cancel unit
    apply pm_neg
    convert H using 1 <;> dsimp only [K] <;> columns <;> simp only [n4,zero_mul,mul_zero,sub_zero,zero_sub] <;> ring

/-- At the shared exceptional edge the other two primes give two corner
comparisons. The signs in the comparison depend on the chosen orientations. -/
theorem p_phase {s : ℕ} {a b c : G} (t : Bool) (h : ECE t a b c)
    (C : Component s a) (uB : IsUnit (C.f (star b))) :
    PM (C.f ((b*(star c)^2)^2)) (C.f (star ((b*(star c)^2)^2))) := by
  let f := C.f
  have n2 : f a^2=0 := C.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (e2 t a b c)=0 := by cases t <;> columns <;> simp [n2,n6]
  have H := edge_zero (layout_diff h f) zero
  let K := f (star a)^8 * f (star b)^2
  have unit : IsUnit K := (C.other.pow 8).mul (uB.pow 2)
  apply pm_cancel unit
  convert H using 1 <;> dsimp only [K,f] <;> columns <;> simp only [show C.f a^8=0 from n8,mul_zero,sub_zero] <;> ring

theorem r_phase {s : ℕ} {a b c : G} (t : Bool) (h : ECE t a b c)
    (C : Component s c) (ub : IsUnit (C.f b)) :
    PM (C.f ((a^4*b)^2)) (C.f (star ((a^4*b)^2))) := by
  let f := C.f
  have n2 : f c^2=0 := C.kill
  have n4 : f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (e2 t a b c)=0 := by cases t <;> columns <;> simp [n2]
  have H := edge_zero (layout_diff h f) zero
  let K := f (star c)^4 * f b^2
  have unit : IsUnit K := (C.other.pow 4).mul (ub.pow 2)
  apply pm_symm
  apply pm_cancel unit
  have negR {x y : ZMod (s^2)} (hh : PM x (-y)) : PM x y := pm_symm (pm_neg (pm_symm hh))
  apply negR
  convert H using 1 <;> dsimp only [K,f] <;> columns <;> simp only [show C.f c^4=0 from n4,zero_mul,mul_zero,sub_zero,zero_sub] <;> ring

#print axioms corner_phase
#print axioms p_phase
#print axioms r_phase
end ThreePrimeResidual
