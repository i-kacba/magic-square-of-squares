import MagicSquareResearch.WitnessCubedTwoFree
import MagicSquareResearch.ThreePrimeLayoutContent

/-! A rank-four mixed cubed/squared profile and four exceptional rational sections. -/
namespace MagicSquareCenter.Witness.CubedSquaredFour

open ThreePrimeResidual ThreePrimeResidual.Physical
open ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit (area signedG)
open ResidualFourBlock (determinant errors determinant_needed)

private def pIndex : Fin 4 → ℕ := ![4,0,0,6]
private def qIndex : Fin 4 → ℕ := ![0,3,4,4]
private def rIndex : Fin 4 → ℕ := ![2,0,2,0]
def projectionSign : Fin 4 → Bool := ![true,false,true,true]

def raw (P Q R S : G) (j : Fin 4) :=
  Physical.block P 6 (pIndex j)*Physical.block Q 4 (qIndex j)*
    Physical.block R 2 (rIndex j)*Physical.block S 2 2

def strip (P Q Z : G) : Fin 4 → G :=
  ![CubedTwoFree.cubedPart P 4*(star Q)^8*Z,
    -((star P)^12*(Q^3*star Q)^2*star Z),
    (star P)^12*Q^8*Z,
    P^12*Q^8*star Z]

theorem projected_word (P Q R S : G) (i : Fin 4) :
    (signedG (projectionSign i) ((raw P Q R S i)^2)).im =
      (S^4*strip P Q (R^4) i).im := by
  apply congrArg Zsqrtd.im
  fin_cases i <;>
    simp [raw,strip,projectionSign,pIndex,qIndex,rIndex,CubedTwoFree.cubedPart,
      Physical.block,signedG,mul_pow,←pow_mul,star_pow] <;> ring

/-- At the interior depth of the selected cubed row the displacement is
divisible by p⁴, independently of the other blocks or projection sign. -/
theorem deeper_corner_dvd {p : ℕ} {P W : G} {j : ℕ}
    (NP : normZ P=p) (h : j=2 ∨ j=3 ∨ j=4) :
    (p:ℤ)^4 ∣ offset (Physical.block P 6 j*W) := by
  have E : (p:G)=P*star P := by
    rw [←Int.cast_natCast,←NP,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  have D : ((p^2:ℕ):G) ∣ Physical.block P 6 j := by
    rw [Nat.cast_pow,E]
    rcases h with rfl|rfl|rfl
    · exact ⟨(star P)^2,by norm_num [Physical.block]; ring⟩
    · exact ⟨P*star P,by norm_num [Physical.block]; ring⟩
    · exact ⟨P^2,by norm_num [Physical.block]; ring⟩
  simpa only [Nat.cast_pow,←pow_mul] using
    FullPrime.rational_square_divides_offset (dvd_mul_of_dvd_left D W)

private theorem strip_linear (P Q Z : G) :
    strip P Q Z=fun j => (Z.re:G)*strip P Q 1 j+(Z.im:G)*strip P Q ⟨0,1⟩ j := by
  funext j
  fin_cases j <;> ext <;>
    simp [strip,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_add,Zsqrtd.im_add] <;> ring

def A (P Q : G) : ℤ := area (errors (strip P Q 1)).1 (errors (strip P Q 1)).2

def B (P Q : G) : ℤ :=
  area (errors (strip P Q 1)).1 (errors (strip P Q ⟨0,1⟩)).2 +
    area (errors (strip P Q ⟨0,1⟩)).1 (errors (strip P Q 1)).2

def C (P Q : G) : ℤ := area (errors (strip P Q ⟨0,1⟩)).1 (errors (strip P Q ⟨0,1⟩)).2

theorem determinant_form (P Q Z : G) :
    determinant (strip P Q Z)=A P Q*Z.re^2+B P Q*Z.re*Z.im+C P Q*Z.im^2 := by
  rw [strip_linear]
  exact OneStarRankFour.determinant_quadratic _ _ Z.re Z.im

/-- Q=P, R=P³, S=P⁵ is a genuine fourth-power anchor in this signed
profile, with one displacement zero. -/
theorem same_generator_anchor (P : G) (j : Fin 4) :
    (signedG (projectionSign j) ((raw P P (P^3) (P^5) j)^2)).im =
      directions ((P^40*(star P)^12).im) 0 j := by
  have h : (P^26*(star P)^26).im=0 := by
    have eq : star (P^26*(star P)^26)=P^26*(star P)^26 := by
      simp only [star_mul,star_pow,star_star]
    have I := congrArg Zsqrtd.im eq
    rw [Zsqrtd.im_star] at I
    omega
  rw [projected_word]
  fin_cases j
  · change ((P^5)^4*strip P P ((P^3)^4) 0).im = _
    have eq : (P^5)^4*strip P P ((P^3)^4) 0=P^40*(star P)^12 := by
      simp [strip,CubedTwoFree.cubedPart,Physical.block,mul_pow,←pow_mul] <;> ring
    rw [eq]
    rfl
  · change ((P^5)^4*strip P P ((P^3)^4) 1).im = _
    have eq : (P^5)^4*strip P P ((P^3)^4) 1=-(P^26*(star P)^26) := by
      simp [strip,mul_pow,←pow_mul,star_pow] <;> ring
    rw [eq,Zsqrtd.im_neg,h,neg_zero]
    rfl
  · change ((P^5)^4*strip P P ((P^3)^4) 2).im = _
    have eq : (P^5)^4*strip P P ((P^3)^4) 2=P^40*(star P)^12 := by
      simp [strip,mul_pow,←pow_mul] <;> ring
    rw [eq]
    simp [directions]
  · change ((P^5)^4*strip P P ((P^3)^4) 3).im = _
    have eq : (P^5)^4*strip P P ((P^3)^4) 3=P^40*(star P)^12 := by
      simp [strip,mul_pow,←pow_mul,star_pow] <;> ring
    rw [eq]
    simp [directions]

/-- On F=λH, the equation for the unit phase V is
(T+λ-1)V=λD-(λ+1). Taking the squared norm gives the section equation. -/
theorem secant_norm {l tr ti dr di vr vi : ℚ}
    (T : tr^2+ti^2=1) (D : dr^2+di^2=1) (V : vr^2+vi^2=1)
    (re : (tr+l-1)*vr-ti*vi=l*dr-(l+1))
    (im : (tr+l-1)*vi+ti*vr=l*di) :
    2*l*(l+1)*dr+2*(l-1)*tr=l^2+4*l-1 := by
  have E : (l*dr-(l+1))^2+(l*di)^2=(tr+l-1)^2+ti^2 := by
    rw [←re,←im]
    linear_combination ((tr+l-1)^2+ti^2)*V
  linear_combination -E + l^2*D - T

/-- The nonzero coefficient case is also sufficient on the norm-one quotient. -/
theorem secant_from_norm {l tr ti dr di : ℚ}
    (T : tr^2+ti^2=1) (D : dr^2+di^2=1)
    (nz : (tr+l-1)^2+ti^2≠0)
    (h : 2*l*(l+1)*dr+2*(l-1)*tr=l^2+4*l-1) :
    ∃ vr vi : ℚ, vr^2+vi^2=1 ∧
      (tr+l-1)*vr-ti*vi=l*dr-(l+1) ∧ (tr+l-1)*vi+ti*vr=l*di := by
  let a := tr+l-1
  let b := ti
  let c := l*dr-(l+1)
  let d := l*di
  let n := a^2+b^2
  have E : c^2+d^2=n := by
    dsimp [c,d,n,a,b]
    linear_combination -h+l^2*D-T
  have N : n≠0 := nz
  change ∃ vr vi : ℚ, vr^2+vi^2=1 ∧ a*vr-b*vi=c ∧ a*vi+b*vr=d
  refine ⟨(a*c+b*d)/n,(a*d-b*c)/n,?_,?_,?_⟩
  · field_simp [N]
    dsimp [n] at E ⊢
    linear_combination (a^2+b^2)*E
  · field_simp [N]
    dsimp [n]
    ring
  · field_simp [N]
    dsimp [n]
    ring

/-- Distinguishes the possible shared numerator/denominator roots of the
quadratic-in-t² description of the section. -/
theorem section_resultant (l : ℚ) :
    (l^2-1)*(3*l-1)*(l+3)-(l-1)*(l-3)*(l+1)*(3*l+1)=16*l*(l^2-1) := by
  ring

def halfRe (t : ℚ) : ℚ := (1-t^2)/(1+t^2)

theorem half_angle_constraint {l t z : ℚ}
    (h : 2*l*(l+1)*halfRe z+2*(l-1)*halfRe t=l^2+4*l-1) :
    l^2-1+(l-1)*(l-3)*t^2-(l+1)*(3*l+1)*z^2-
      (3*l-1)*(l+3)*t^2*z^2=0 := by
  have hn (a : ℚ) : 1+a^2≠0 := by positivity
  unfold halfRe at h
  field_simp [hn] at h
  linear_combination h

private def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) _

set_option maxRecDepth 8192 in
private theorem tableA : ∀ (x y z : ZMod 9), x^2-5*y^2-6*z^2=0 →
    red x=0 ∧ red y=0 ∧ red z=0 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem tableB : ∀ (x y z : ZMod 9), 2*x^2-3*y^2-z^2=0 →
    red x=0 ∧ red y=0 ∧ red z=0 := by decide +kernel

private theorem descent (a b c : ℤ) (hlocal : ∀ x y z : ZMod 9,
    (a:ZMod 9)*x^2+(b:ZMod 9)*y^2+(c:ZMod 9)*z^2=0 →
    red x=0 ∧ red y=0 ∧ red z=0) (x y z : ℤ)
    (h : a*x^2+b*y^2+c*z^2=0) : x=0 ∧ y=0 ∧ z=0 := by
  have claim (n : ℕ) : ∀ x y z : ℤ, x.natAbs+y.natAbs+z.natAbs=n →
      a*x^2+b*y^2+c*z^2=0 → x=0 ∧ y=0 ∧ z=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y z size eq
      by_cases N : n=0
      · exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega),
          Int.natAbs_eq_zero.mp (by omega)⟩
      have hh := hlocal (x:ZMod 9) (y:ZMod 9) (z:ZMod 9) (by simpa using congrArg (fun n : ℤ => (n:ZMod 9)) eq)
      have toDiv (t : ℤ) (u : red (t:ZMod 9)=0) : (3:ℤ) ∣ t :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa only [map_intCast] using u)
      obtain ⟨X,rfl⟩ := toDiv x hh.1
      obtain ⟨Y,rfl⟩ := toDiv y hh.2.1
      obtain ⟨Z,rfl⟩ := toDiv z hh.2.2
      have less : X.natAbs+Y.natAbs+Z.natAbs<n := by
        simp only [Int.natAbs_mul,show (3:ℤ).natAbs=3 by decide] at size
        omega
      obtain ⟨hx,hy,hz⟩ := ih _ less X Y Z rfl (by nlinarith only [eq])
      simp [hx,hy,hz]
  exact claim _ x y z rfl h

private theorem noDiagonal (a b c : ℤ)
    (hlocal : ∀ x y z : ZMod 9,
      (a:ZMod 9)*x^2+(b:ZMod 9)*y^2+(c:ZMod 9)*z^2=0 →
      red x=0 ∧ red y=0 ∧ red z=0)
    (x y : ℚ) (h : (a:ℚ)*x^2+(b:ℚ)*y^2+(c:ℚ)=0) : False := by
  let X : ℤ := x.num*y.den
  let Y : ℤ := y.num*x.den
  let Z : ℤ := (x.den:ℤ)*y.den
  have xd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  have yd : (y.den:ℚ)≠0 := by exact_mod_cast y.den_nz
  have ex : (x.num:ℚ)=x*x.den := (div_eq_iff xd).mp x.num_div_den
  have ey : (y.num:ℚ)=y*y.den := (div_eq_iff yd).mp y.num_div_den
  have eq : a*X^2+b*Y^2+c*Z^2=0 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    dsimp [X,Y,Z]
    push_cast
    rw [ex,ey]
    linear_combination ((x.den:ℚ)*(y.den:ℚ))^2*h
  have nz : (Z:ℚ)≠0 := by
    change (((x.den:ℤ)*y.den:ℤ):ℚ)≠0
    push_cast
    exact mul_ne_zero xd yd
  exact nz (by simp [(descent a b c hlocal X Y Z eq).2.2])

theorem no_conic_A (x y : ℚ) : x^2≠5+6*y^2 := by
  intro h
  apply noDiagonal 1 (-6) (-5) (x:=x) (y:=y)
  · intro X Y Z E
    have H : X^2-5*Z^2-6*Y^2=0 := by
      push_cast at E
      linear_combination E
    exact ⟨(tableA X Z Y H).1,(tableA X Z Y H).2.2,(tableA X Z Y H).2.1⟩
  · push_cast
    linear_combination h

theorem no_conic_B (x y : ℚ) : 2*x^2-3*y^2≠1 := by
  intro h
  apply noDiagonal 2 (-3) (-1) (x:=x) (y:=y)
  · intro X Y Z E
    apply tableB
    push_cast at E
    linear_combination E
  · push_cast
    linear_combination h

/-- All four nontrivial conic specializations of the half-angle equation
have an obstruction at 3. This covers all rational finite charts. -/
theorem no_exceptional_secants {l t z : ℚ}
    (special : l=3 ∨ l= -1/3 ∨ l=1/3 ∨ l= -3)
    (h : 2*l*(l+1)*halfRe z+2*(l-1)*halfRe t=l^2+4*l-1) : False := by
  have e := half_angle_constraint h
  rcases special with rfl|rfl|rfl|rfl
  · have E : z^2*(5+6*t^2)=1 := by
      norm_num at e
      linear_combination -e/8
    apply no_conic_A z⁻¹ t
    have nz : z≠0 := by intro H; simp [H] at E
    field_simp [nz]
    nlinarith only [E]
  · have E : t^2*(5+6*z^2)=1 := by
      norm_num at e
      linear_combination (9/8)*e
    apply no_conic_A t⁻¹ z
    have nz : t≠0 := by intro H; simp [H] at E
    field_simp [nz]
    nlinarith only [E]
  · apply no_conic_B t z
    norm_num at e
    linear_combination (9/8)*e
  · apply no_conic_B z t
    norm_num at e
    linear_combination -e/8

abbrev F := ZMod 43
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def Congruent (X Y : G) : Prop := (X.re:F)=Y.re ∧ (X.im:F)=Y.im

private theorem cong_mul {X Y S T : G} (h : Congruent X Y) (k : Congruent S T) :
    Congruent (X*S) (Y*T) := by
  rcases h with ⟨xr,xi⟩
  rcases k with ⟨sr,si⟩
  constructor <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,xr,xi,sr,si]

private theorem cong_star {X Y : G} (h : Congruent X Y) :
    Congruent (star X) (star Y) :=
  ⟨h.1,by simpa only [Zsqrtd.im_star,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_pow {X Y : G} (h : Congruent X Y) (n : ℕ) :
    Congruent (X^n) (Y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨rfl,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact cong_mul ih h

private theorem cong_neg {X Y : G} (h : Congruent X Y) :
    Congruent (-X) (-Y) :=
  ⟨by simpa only [Zsqrtd.re_neg,Int.cast_neg] using congrArg Neg.neg h.1,
   by simpa only [Zsqrtd.im_neg,Int.cast_neg] using congrArg Neg.neg h.2⟩

private theorem cong_strip {P Q X Y : G} (Z : G) (hp : Congruent P X) (hq : Congruent Q Y) (j : Fin 4) :
    Congruent (strip P Q Z j) (strip X Y Z j) := by
  have K : Congruent Z Z := ⟨rfl,rfl⟩
  have p4 : Congruent (CubedTwoFree.cubedPart P 4) (CubedTwoFree.cubedPart X 4) :=
    cong_pow (cong_mul (cong_pow hp 4) (cong_pow (cong_star hp) 2)) 2
  have q3 : Congruent ((Q^3*star Q)^2) ((Y^3*star Y)^2) :=
    cong_pow (cong_mul (cong_pow hq 3) (cong_star hq)) 2
  have p12 := cong_pow (cong_star hp) 12
  have q8 := cong_pow hq 8
  fin_cases j
  · exact cong_mul (cong_mul p4 (cong_pow (cong_star hq) 8)) K
  · exact cong_neg (cong_mul (cong_mul p12 q3) (cong_star K))
  · exact cong_mul (cong_mul p12 q8) K
  · exact cong_mul (cong_mul (cong_pow hp 12) q8) (cong_star K)

private theorem cong_det {L H : Fin 4 → G} (h : ∀ i, Congruent (L i) (H i)) :
    (determinant L:F)=determinant H := by
  simp only [determinant,errors,area,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,(h 0).1,(h 0).2,(h 1).1,(h 1).2,
    (h 2).1,(h 2).2,(h 3).1,(h 3).2]

def fixedP : G := ⟨5,4⟩
def fixedQ : G := ⟨80,-13⟩
private def a43 : F := A fixedP fixedQ
private def b43 : F := B fixedP fixedQ
private def c43 : F := C fixedP fixedQ

private theorem nonzero_a : a43≠0 := by decide +kernel

/-- Kernel enumeration of all 43 values of a possible square root. -/
theorem nonsquare_delta : ∀ t : F, t^2≠b43^2-4*a43*c43 := by
  decide +kernel

private theorem no_projective_root (x y : F) (nz : x≠0 ∨ y≠0)
    (h : a43*x^2+b43*x*y+c43*y^2=0) : False := by
  by_cases hy : y=0
  · have hx : x≠0 := nz.resolve_right (fun k => k hy)
    exact mul_ne_zero nonzero_a (pow_ne_zero 2 hx) (by simpa [hy] using h)
  · have D : (2*a43*x+b43*y)^2=(b43^2-4*a43*c43)*y^2 := by
      linear_combination 4*a43*h
    apply nonsquare_delta ((2*a43*x+b43*y)/y)
    rw [div_pow]
    exact (div_eq_iff (pow_ne_zero 2 hy)).2 D

/-- The entire pair of residue classes modulo 43 is excluded, for all free
blocks R and S with unit R norm modulo 43 and S nonzero. -/
theorem excluded_mod43 {P Q R S : G} {a b : ℤ}
    (hp : Congruent P fixedP) (hq : Congruent Q fixedQ)
    (hr : (normZ R:F)≠0) (hs : S≠0)
    (aligned : ∀ j, (signedG (projectionSign j) ((raw P Q R S j)^2)).im=directions a b j) : False := by
  let Z := R^4
  let x : F := Z.re
  let y : F := Z.im
  have nz : x≠0 ∨ y≠0 := by
    by_contra! h
    have H : (normZ Z:F)=0 := by
      simp only [normZ,Int.cast_add,Int.cast_pow]
      change x^2+y^2=0
      simp [h.1,h.2]
    rw [show Z=R^4 by rfl,normZ_pow,Int.cast_pow] at H
    exact (pow_ne_zero 4 hr) H
  have z : determinant (strip P Q Z)=0 :=
    determinant_needed (W:=S^4) (pow_ne_zero 4 hs)
      (fun j => (projected_word P Q R S j).symm.trans (aligned j))
  have D := cong_det (cong_strip Z hp hq)
  rw [z,Int.cast_zero,determinant_form fixedP fixedQ] at D
  apply no_projective_root x y nz
  simpa only [a43,b43,c43,x,y,Int.cast_add,Int.cast_mul,Int.cast_pow] using D.symm

#print axioms excluded_mod43
#print axioms projected_word
#print axioms deeper_corner_dvd
#print axioms determinant_form
#print axioms same_generator_anchor
#print axioms secant_norm
#print axioms secant_from_norm
#print axioms no_exceptional_secants

end MagicSquareCenter.Witness.CubedSquaredFour
