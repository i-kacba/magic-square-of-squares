import MagicSquareResearch.ThreePrimeResidualPhase

/-! Local comparisons for the ECE matrices with different exceptional edges. -/
namespace ThreePrimeResidual.Other

def edge2 (t : Bool) (a b c : G) :=
  a*(star a)^3 * (if t then b^2 * c^2 else (star b)^2 * (star c)^2)
def edge3 (a b c : G) := (star a)^4*b^2*(c*star c)

def Realizes (t : Bool) (a b c : G) : Prop :=
  Layout (offset (c0 a b c)) (offset (c1 a b c)) (offset (edge2 t a b c)) (offset (edge3 a b c))

def cornerFactor (t : Bool) (a c : G) := a * (if t then c else (star c)^2)

private theorem transPM {R : Type*} [Ring R] {x y z : R} (h : PM x y) (k : PM y z) :
    PM x z := by unfold PM at *; grind

macro "expandECE" : tactic => `(tactic|
  simp only [diff,c0,c1,edge2,edge3,cornerFactor, Bool.false_eq_true,if_false,if_true,
    star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

/-- For the negative weight at edge 2 compare columns 1 and 2. For the
positive weight use the two edges, both determined by the surviving corner. -/
theorem corner_phase {s : ℕ} {a b c : G} (t : Bool) (h : Realizes t a b c)
    (Q : Component s b) (ua : IsUnit (Q.f a)) (uA : IsUnit (Q.f (star a)))
    (uC : IsUnit (Q.f (star c))) :
    PM (Q.f ((cornerFactor t a c)^2)) (Q.f (star ((cornerFactor t a c)^2))) := by
  let f := Q.f
  have n2 : f b^2=0 := Q.kill
  have n4 : f b^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have z : diff f (c0 a b c)=0 := by columns; simp [n2]
  have hits := corner_zero (layout_diff h f) z
  change PM (f _) (f _)
  cases t
  · let K := f (star a)^6 * f (star b)^4
    have unit : IsUnit K := (uA.pow 6).mul (Q.other.pow 4)
    apply pm_symm
    apply pm_cancel unit
    convert hits.1 using 1 <;> dsimp only [K] <;> expandECE <;>
      simp only [n4,mul_zero,zero_mul,sub_zero] <;> ring
  · have hh := transPM (pm_symm hits.2) hits.1
    let K := f a^6 * f (star b)^4 * f (star c)^2
    have unit : IsUnit K := ((ua.pow 6).mul (Q.other.pow 4)).mul (uC.pow 2)
    apply pm_cancel unit
    have strip {x y : ZMod (s^2)} (hh : PM (-x) (-y)) : PM x y := by unfold PM at *; grind
    apply strip
    convert hh using 1 <;> dsimp only [K] <;> expandECE <;>
      simp only [n4,mul_zero,zero_mul,zero_sub] <;> ring

theorem p_phase {s : ℕ} {a b c : G} (t : Bool) (h : Realizes t a b c)
    (P : Component s a) (uB : IsUnit (P.f (star b))) :
    PM (P.f ((b*(star c)^2)^2)) (P.f (star ((b*(star c)^2)^2))) := by
  let f := P.f
  have n2 : f a^2=0 := P.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (edge2 t a b c)=0 := by cases t <;> expandECE <;> simp [n2,n6]
  have H := edge_zero (layout_diff h f) zero
  let K := f (star a)^8 * f (star b)^2
  have unit : IsUnit K := (P.other.pow 8).mul (uB.pow 2)
  apply pm_cancel unit
  convert H using 1 <;> dsimp only [K,f] <;> columns <;>
    simp only [show P.f a^8=0 from n8,mul_zero,sub_zero] <;> ring

private theorem last_edge_zero {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d)
    (hd : d=0) : PM a b := by
  obtain ⟨u,v,hu,hv,_,h⟩ := h
  subst d
  unfold PM at *
  grind

theorem r_phase {s : ℕ} {a b c : G} (t : Bool) (h : Realizes t a b c)
    (R : Component s c) (ub : IsUnit (R.f b)) :
    PM (R.f ((a^4*b)^2)) (R.f (star ((a^4*b)^2))) := by
  let f := R.f
  have n2 : f c^2=0 := R.kill
  have n4 : f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (edge3 a b c)=0 := by expandECE; simp [n2]
  have H := last_edge_zero (layout_diff h f) zero
  let K := f (star c)^4 * f b^2
  have unit : IsUnit K := (R.other.pow 4).mul (ub.pow 2)
  apply pm_symm
  apply pm_cancel unit
  have negR {x y : ZMod (s^2)} (hh : PM x (-y)) : PM x y := pm_symm (pm_neg (pm_symm hh))
  apply negR
  convert H using 1 <;> dsimp only [K,f] <;> columns <;>
    simp only [show R.f c^4=0 from n4,zero_mul,mul_zero,sub_zero,zero_sub] <;> ring

#print axioms corner_phase
#print axioms p_phase
#print axioms r_phase
end ThreePrimeResidual.Other
