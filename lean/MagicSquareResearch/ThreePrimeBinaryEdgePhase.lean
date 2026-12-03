import MagicSquareResearch.ThreePrimeBinaryTwoFullEdge
import MagicSquareResearch.ThreePrimeBinaryEdgeSigns

/-! Coupled phase equations after the mod-eight multiplier classification. -/
namespace ThreePrimeResidual.Physical.Binary
open Complex

private theorem normalized {P Q t : ℂ} (q0 : Q≠0) (circ : t*star t=1) (off : t.im≠0)
    {a c h : ℤ} (sa : a=1 ∨ a= -1) (sc : c=1 ∨ c= -1) (sh : h=2 ∨ h= -2)
    (E : (2*a:ℂ)*Q*star t+(c:ℂ)*star Q+(-c:ℂ)*star Q*star t=(2*a:ℂ)*star P)
    (F : (-2*c:ℂ)*P*t+(-c:ℂ)*star P+(-c:ℂ)*star P*t=(2*h:ℂ)*star Q) : False := by
  have E' := congrArg star E
  simp only [star_add,star_mul,star_neg,star_intCast,star_ofNat,star_star] at E'
  have sign : a*c=1 ∨ a*c= -1 := by rcases sa with rfl|rfl <;> rcases sc with rfl|rfl <;> norm_num
  have ksign : -2*c*h=4 ∨ -2*c*h= -4 := by rcases sh with rfl|rfl <;> rcases sc with rfl|rfl <;> norm_num
  have aa : (a:ℂ)^2=1 := by rcases sa with rfl|rfl <;> norm_num
  have cc : (c:ℂ)^2=1 := by rcases sc with rfl|rfl <;> norm_num
  apply ff_edge_phase (P:=P) (Q:=Q) (t:=t) q0 circ off (a*c) (-2*c*h) sign ksign
  · push_cast
    linear_combination -(a:ℂ)*t*E+(2*(a:ℂ)^2*Q-(a:ℂ)*c*star Q)*circ+(2*Q-2*t*star P)*aa
  · push_cast
    linear_combination -(a:ℂ)*E'+(2*t*star Q-2*P)*aa
  · push_cast
    linear_combination -(c:ℂ)*F-(star P*(1+t)+2*P*t)*cc

private theorem phases {P Q t : ℂ} (p0 : P≠0) (q0 : Q≠0) (circ : t*star t=1) (off : t.im≠0)
    {a b c d μ h : ℤ} (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1)
    (cases' : (μ=a ∧ d= -c ∧ b= -c ∧ (h=2 ∨ h= -2)) ∨
      (h=b ∧ d=c ∧ a=c ∧ (μ=2 ∨ μ= -2)))
    (E : (2*a:ℂ)*Q*star t+(c:ℂ)*star Q+(d:ℂ)*star Q*star t=(2*μ:ℂ)*star P)
    (F : (2*b:ℂ)*P*t+(-c:ℂ)*star P+(d:ℂ)*star P*t=(2*h:ℂ)*star Q) : False := by
  rcases cases' with ⟨u,v,w,small⟩|⟨u,v,w,small⟩
  · subst μ; subst d; subst b
    apply normalized (P:=P) (Q:=Q) (t:=t) q0 circ off sa sc small <;> push_cast <;> push_cast at E F <;>
      first | linear_combination E | linear_combination F
  · subst h; subst d; subst a
    apply normalized (P:=Q) (Q:=P) (t:=star t) p0 (by rwa [star_star,mul_comm]) (by simpa using off)
      sb (c:= -c) (by omega) small <;>
      simp only [star_star,Int.cast_neg,neg_neg] <;> push_cast at E F <;>
      first | linear_combination E | linear_combination F

/-- Order-free Gaussian form of the edge obstruction. -/
theorem edge_phase_excluded {P Q R : G} {D : ℤ} (dp : 0<D) (np : P≠0) (nq : Q≠0) (nr : normZ R=D^2)
    (off : R.im≠0) (p8 : AtEight P 1) (q8 : AtEight Q 1) (r8 : AtEight R 1) (d8 : AtEight (D:G) 1)
    {a b c d μ h : ℤ} (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (low : 0 < |μ*h|) (ub : |μ*h|<4)
    (E : (2*a:G)*Q*R+(c:G)*star Q*D+(d:G)*star Q*R=(2*μ:G)*D*star P)
    (F : (2*b:G)*P*star R+(-c:G)*star P*D+(d:G)*star P*star R=(2*h:G)*D*star Q) : False := by
  have cases' := edge_sign_cases p8 q8 r8 d8 sa sb sc sd low ub E F
  let t : ℂ := star (R:ℂ)/(D:ℂ)
  have dn : (D:ℂ)≠0 := by exact_mod_cast dp.ne'
  have ct : star t=(R:ℂ)/D := by simp [t,star_div₀]
  have starC (z : G) : GaussianInt.toComplex (star z)=star (GaussianInt.toComplex z) := GaussianInt.toComplex_star _
  have C : (R:ℂ)*star (R:ℂ)=(D:ℂ)^2 := by
    have gauss : R*star R=(D:G)^2 := by rw [←Zsqrtd.norm_eq_mul_conj,←normZ_eq,nr,Int.cast_pow]
    simpa only [map_mul,map_pow,map_intCast,starC] using congrArg GaussianInt.toComplex gauss
  have ci : t*star t=1 := by rw [ct]; dsimp only [t]; field_simp [dn]; linear_combination C
  have im : t.im≠0 := by
    have value : t.im= -(R.im:ℝ)/(D:ℝ) := by
      change ((star (R:ℂ))/((D:ℝ):ℂ)).im=_
      simp [Complex.div_ofReal_im,Complex.star_def]
    rw [value]; exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast off)) (by exact_mod_cast dp.ne')
  have e := congrArg GaussianInt.toComplex E
  have f := congrArg GaussianInt.toComplex F
  simp only [map_add,map_mul,map_intCast,map_ofNat,map_neg,starC] at e f
  apply phases (P:=(P:ℂ)) (Q:=(Q:ℂ)) (t:=t) (GaussianInt.toComplex_eq_zero.not.mpr np)
    (GaussianInt.toComplex_eq_zero.not.mpr nq) ci im sa sb sc cases'
  · rw [ct]; field_simp [dn]; linear_combination e
  · dsimp only [t]; field_simp [dn]; linear_combination f

#print axioms edge_phase_excluded
end ThreePrimeResidual.Physical.Binary
