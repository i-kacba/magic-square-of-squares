import MagicSquareResearch.ThreePrimeResidualOtherPhase

/-! The two exceptional-prime comparisons for the remaining EFC matrices. -/
namespace ThreePrimeResidual.EFC

def w0 (a b c : G) := (star a)^4*(star b)^2*(c*star c)
def w1 (a b c : G) := (star a)^4*b^2*(star c)^2
def w2 (t : Bool) (a b c : G) := a*(star a)^3*(star b)^2*(if t then c^2 else (star c)^2)
def w3 (a b c : G) := (star a)^4*b^2*c^2
def Realizes (t : Bool) (a b c : G) :=
  Layout (offset (w0 a b c)) (offset (w1 a b c)) (offset (w2 t a b c)) (offset (w3 a b c))

macro "efc_expand" : tactic => `(tactic|
  simp only [diff,w0,w1,w2,w3,Bool.false_eq_true,if_false,if_true,
    star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

private theorem double_corner {R : Type*} [CommRing R] {a b c d : R} (h : Layout a b c d)
    (z : c=0) : PM d (2*b) := by
  obtain ⟨u,v,_,vsign,cz,dv⟩ := h
  subst c
  unfold PM at *
  grind

/-- S₄(p,r). Edge 2 vanishes, and both extreme columns 1 and 3 have the
same q-factor. Cancelling leaves twice the conjugate fourth power. -/
theorem skew {s : ℕ} {a b c : G} (t : Bool) (h : Realizes t a b c)
    (P : Component s a) (ub : IsUnit (P.f b)) :
    PM (P.f (c^4)) (2*P.f (star (c^4))) := by
  let f := P.f
  have n2 : f a^2=0 := P.kill
  have n6 : f a^6=0 := by rw [show 6=2*3 by decide,pow_mul,n2]; simp
  have n8 : f a^8=0 := by rw [show 8=2*4 by decide,pow_mul,n2]; simp
  have zero : diff f (w2 t a b c)=0 := by cases t <;> efc_expand <;> simp [n2,n6]
  have H := double_corner (layout_diff h f) zero
  let K := f (star a)^8 * f b^4
  apply pm_cancel ((P.other.pow 8).mul (ub.pow 4) : IsUnit K)
  convert H using 1 <;> dsimp only [K,f] <;> efc_expand <;> simp only [show P.f a^8=0 from n8,mul_zero,sub_zero] <;> ring

/-- A₆(r,p). The comparison of edge 2 with column 3 or 1 depends on t. -/
theorem axis {s : ℕ} {a b c : G} (t : Bool) (h : Realizes t a b c)
    (R : Component s c) (ua : IsUnit (R.f a)) (uA : IsUnit (R.f (star a)))
    (ub : IsUnit (R.f b)) (uB : IsUnit (R.f (star b))) :
    PM (R.f (a^6)) (R.f (star (a^6))) := by
  let f := R.f
  have n2 : f c^2=0 := R.kill
  have n4 : f c^4=0 := by rw [show 4=2*2 by decide,pow_mul,n2]; simp
  have zero : diff f (w0 a b c)=0 := by efc_expand; simp [n2]
  have hh := corner_zero (layout_diff h f) zero
  change PM (f _) (f _)
  cases t
  · have H : PM (-(diff f (w3 a b c))) (diff f (w2 false a b c)) := by
      obtain ⟨h1,h2⟩ := hh
      unfold PM at *
      grind
    let K := f a^2 * f (star b)^4 * f (star c)^4
    apply pm_cancel (((ua.pow 2).mul (uB.pow 4)).mul (R.other.pow 4) : IsUnit K)
    convert H using 1 <;> (try efc_expand) <;>
      simp only [n4,mul_zero,zero_mul,sub_zero,zero_sub,neg_neg] <;> ring
  · have H : PM (-(diff f (w2 true a b c))) (diff f (w1 a b c)) := by
      have hh' := hh.1
      unfold PM at *
      grind
    let K := f (star a)^2 * f b^4 * f (star c)^4
    apply pm_cancel (((uA.pow 2).mul (ub.pow 4)).mul (R.other.pow 4) : IsUnit K)
    convert H using 1 <;> (try efc_expand) <;>
      simp only [n4,mul_zero,zero_mul,sub_zero,zero_sub,neg_neg] <;> ring

#print axioms axis
#print axioms skew
end ThreePrimeResidual.EFC
