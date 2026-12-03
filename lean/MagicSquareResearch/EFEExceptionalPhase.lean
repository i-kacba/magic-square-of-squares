import MagicSquareResearch.ThreePrimeResidualLayout

/-! The four Schwarz EFE matrices and their signed reductions at the two
exceptional primes. The signs belong to the integer layout, so the same signs
are used at both places. -/
namespace ThreePrimeResidual.EFEExceptional

inductive Matrix where
  | first | second | third | fourth
  deriving DecidableEq

def w0 (a b c : G) := (star a)^4*(star b)^2*(star c)^2
def w1 (m : Matrix) (a b c : G) :=
  (star a)^4 * (match m with
    | .first | .second => (star b)^2*c^2
    | .third => b^2*(star c)^2
    | .fourth => b^2*c^2)
def w2 (m : Matrix) (a b c : G) :=
  a*(star a)^3 * (match m with
    | .first => b^2*(c*star c)
    | .second => b^2*(star c)^2
    | .third | .fourth => (star b)^2*(c*star c))
def w3 (m : Matrix) (a b c : G) :=
  (star a)^4 * b^2 * (match m with
    | .first | .fourth => (star c)^2
    | .second => c*star c
    | .third => c^2)

def Realizes (m : Matrix) (a b c : G) :=
  Layout (offset (w0 a b c)) (offset (w1 m a b c))
    (offset (w2 m a b c)) (offset (w3 m a b c))

structure Orientation where
  eps : ℤ
  eta : ℤ
  delta : ℤ
  eps_sq : eps^2=1
  eta_sq : eta^2=1
  delta_sq : delta^2=1

def Signed {R : Type*} [CommRing R] (o : Orientation) (a b c d : R) :=
  c = (o.eps:R)*(a+(o.delta:R)*b) ∧ d = (o.eta:R)*(a-(o.delta:R)*b)

private theorem eq_sign {a b : ℤ} (h : PM a b) :
    ∃ s : ℤ, s^2=1 ∧ a=s*b := by
  rcases h with h|h
  · exact ⟨1,by norm_num,by simpa using h⟩
  · exact ⟨-1,by norm_num,by simpa using h⟩

theorem signed_layout {a b c d : ℤ} (h : Layout a b c d) : ∃ o, Signed o a b c d := by
  obtain ⟨u,v,hu,hv,hc,hd⟩ := h
  obtain ⟨s0,H0,rfl⟩ := eq_sign hu
  obtain ⟨s1,H1,rfl⟩ := eq_sign hv
  obtain ⟨s2,H2,rfl⟩ := eq_sign hc
  obtain ⟨s3,H3,rfl⟩ := eq_sign hd
  refine ⟨⟨s0*s2,s0*s3,s0*s1,?_,?_,?_⟩,?_⟩
  · rw [mul_pow,H0,H2,one_mul]
  · rw [mul_pow,H0,H3,one_mul]
  · rw [mul_pow,H0,H1,one_mul]
  constructor <;> dsimp only [Int.cast_id]
  · linear_combination -s2*s1*b*H0
  · linear_combination s3*s1*b*H0

theorem signed_diff {a b c d : G} (o : Orientation)
    (h : Signed o (offset a) (offset b) (offset c) (offset d))
    {R : Type*} [CommRing R] (f : G →+* R) :
    Signed o (diff f a) (diff f b) (diff f c) (diff f d) := by
  obtain ⟨hc,hd⟩ := h
  have hc' := congrArg (fun x : ℤ => (x:R)) hc
  have hd' := congrArg (fun x : ℤ => (x:R)) hd
  push_cast at hc' hd'
  unfold Signed
  simp only [diff_eq,hc',hd']
  constructor <;> ring

private theorem scale_cancel {R : Type*} [CommRing R] {k a b c d : R}
    (hk : IsUnit k) (o : Orientation) (h : Signed o (k*a) (k*b) (k*c) (k*d)) :
    Signed o a b c d := by
  rcases h with ⟨hc,hd⟩
  constructor <;> apply (hk.mul_right_inj).mp
  · linear_combination hc
  · linear_combination hd

def pCorner {R : Type*} [CommRing R] (m : Matrix) (x y : R) : R :=
  match m with
  | .first | .second => y^4
  | .third => x^4
  | .fourth => x^4*y^4

def pEdge {R : Type*} [CommRing R] (m : Matrix) (x y : R) : R :=
  match m with
  | .first | .fourth => x^4
  | .second => x^4*y^2
  | .third => x^4*y^4

def rCorner {R : Type*} [CommRing R] (m : Matrix) (u x : R) : R :=
  match m with
  | .first | .second => -u^8*x^4
  | .third => x^4
  | .fourth => -u^8

def rEdge2 {R : Type*} [CommRing R] (m : Matrix) (u x : R) : R :=
  match m with
  | .second => u^2*x^4
  | _ => 0

def rEdge3 {R : Type*} [CommRing R] (m : Matrix) (u x : R) : R :=
  match m with
  | .first | .fourth => x^4
  | .second => 0
  | .third => -u^8

private theorem nilpow {R : Type*} [CommRing R] {x : R} (h : x^2=0) :
    x^4=0 ∧ x^6=0 ∧ x^8=0 := by
  constructor
  · rw [show 4=2*2 by decide,pow_mul,h]; simp
  constructor
  · rw [show 6=2*3 by decide,pow_mul,h]; simp
  · rw [show 8=2*4 by decide,pow_mul,h]; simp

macro "efe_expand" : tactic => `(tactic|
  simp only [diff,w0,w1,w2,w3,pCorner,pEdge,rCorner,rEdge2,rEdge3,
    star_mul,star_pow,star_star,map_mul,map_pow,mul_pow,←pow_mul,Nat.reduceMul])

theorem at_p {s : ℕ} {a b c : G} (m : Matrix) (o : Orientation) (P : Component s a)
    (h : Signed o (offset (w0 a b c)) (offset (w1 m a b c))
      (offset (w2 m a b c)) (offset (w3 m a b c)))
    (ub : IsUnit (P.f (star b))) (uc : IsUnit (P.f (star c)))
    {x y : ZMod (s^2)} (hx : x*P.f (star b)=P.f b) (hy : y*P.f (star c)=P.f c) :
    Signed o 1 (pCorner m x y) 0 (pEdge m x y) := by
  let k := P.f (star a)^8*P.f (star b)^4*P.f (star c)^4
  have hK : IsUnit k := ((P.other.pow 8).mul (ub.pow 4)).mul (uc.pow 4)
  have ⟨_,h6,h8⟩ := nilpow P.kill
  have hh := signed_diff o h P.f
  apply scale_cancel hK
  cases m <;> convert hh using 1 <;> dsimp only [k] <;> efe_expand <;>
    simp only [P.kill,h6,h8,←hx,←hy,mul_pow,mul_zero,zero_mul,sub_zero] <;> ring

theorem at_r {s : ℕ} {a b c : G} (m : Matrix) (o : Orientation) (R : Component s c)
    (h : Signed o (offset (w0 a b c)) (offset (w1 m a b c))
      (offset (w2 m a b c)) (offset (w3 m a b c)))
    (ua : IsUnit (R.f (star a))) (ub : IsUnit (R.f (star b)))
    {u x : ZMod (s^2)} (hu : u*R.f (star a)=R.f a) (hx : x*R.f (star b)=R.f b) :
    Signed o 1 (rCorner m u x) (rEdge2 m u x) (rEdge3 m u x) := by
  let k := R.f (star a)^8*R.f (star b)^4*R.f (star c)^4
  have hK : IsUnit k := ((ua.pow 8).mul (ub.pow 4)).mul (R.other.pow 4)
  have ⟨h4,_,_⟩ := nilpow R.kill
  have hh := signed_diff o h R.f
  apply scale_cancel hK
  cases m <;> convert hh using 1 <;> dsimp only [k] <;> efe_expand <;>
    simp only [R.kill,h4,←hu,←hx,mul_pow,mul_zero,zero_mul,sub_zero,zero_sub] <;> ring

theorem sign_sq {R : Type*} [CommRing R] (s : ℤ) (hs : s^2=1) :
    (s:R)^2=1 := by
  have H := congrArg (fun x : ℤ => (x:R)) hs
  push_cast at H
  exact H

/-- The nonzero edge is doubled when the other edge vanishes. -/
theorem sum_edge_zero {R : Type*} [CommRing R] (o : Orientation) {b d : R}
    (h : Signed o 1 b 0 d) : b= -(o.delta:R) ∧ d=2*(o.eta:R) := by
  obtain ⟨hc,hd⟩ := h
  have E := sign_sq (R:=R) o.eps o.eps_sq
  have D := sign_sq (R:=R) o.delta o.delta_sq
  have hx : 1+(o.delta:R)*b=0 := by linear_combination -(o.eps:R)*hc-(1+(o.delta:R)*b)*E
  have hy : b= -(o.delta:R) := by linear_combination (o.delta:R)*hx-b*D
  exact ⟨hy,by linear_combination hd-(o.eta:R)*hx⟩

theorem diff_edge_zero {R : Type*} [CommRing R] (o : Orientation) {b c : R}
    (h : Signed o 1 b c 0) : b=(o.delta:R) ∧ c=2*(o.eps:R) := by
  obtain ⟨hc,hd⟩ := h
  have E := sign_sq (R:=R) o.eta o.eta_sq
  have D := sign_sq (R:=R) o.delta o.delta_sq
  have hx : 1-(o.delta:R)*b=0 := by linear_combination -(o.eta:R)*hd-(1-(o.delta:R)*b)*E
  have hy : b=(o.delta:R) := by linear_combination -(o.delta:R)*hx-b*D
  exact ⟨hy,by linear_combination hc-(o.eps:R)*hx⟩

#print axioms signed_layout
#print axioms at_p
#print axioms at_r
#print axioms sum_edge_zero
#print axioms diff_edge_zero
end ThreePrimeResidual.EFEExceptional

