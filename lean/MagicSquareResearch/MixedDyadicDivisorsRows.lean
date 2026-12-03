import MagicSquareResearch.MixedDyadicDivisorsEvaluation
import MagicSquareResearch.MixedDyadicDivisorsFields
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.AdjoinRoot

/-! Four dyadic function-evaluation rows in the product of the three groups of units modulo squares. -/
namespace MagicSquareCenter.MixedDyadicDivisors
open Polynomial
open scoped Classical
noncomputable section

abbrev SquareClasses (E : Type*) [CommRing E] := Eˣ ⧸ (powMonoidHom (α:=Eˣ) 2).range

variable {E : Type*} [Field E]
def squareClass (x : E) (hx : x≠0) : SquareClasses E :=
  QuotientGroup.mk' _ (Units.mk0 x hx)

theorem class_remove_square {a s v : E} (ha : a≠0) (hs : s≠0) (hv : v≠0)
    (H : v=a*s^2) : squareClass v hv=squareClass a ha := by
  let t := Units.mk0 s hs
  have B : (QuotientGroup.mk' _ (t^2) : SquareClasses E)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
  have eq : Units.mk0 v hv=Units.mk0 a ha*t^2 := by apply Units.ext; exact H
  rw [squareClass,eq,map_mul,B]
  exact mul_one (squareClass a ha)

variable [CharZero E] [Algebra Q E]

/-- Row order T, x=-124, the F-Weierstrass pair, and the divisor with u=x²-30x-23. -/
def rowValues (f : Factors) (z : E) : Fin 4 → E :=
  ![value z 0, -124-z, if aeval z f.F=0 then -z*aeval z f.G else aeval z f.F,
    z^2-30*z-23]

theorem rowValues_ne_zero (f : Factors) {z : E} (Z : curve z=0) (i : Fin 4) :
    rowValues f z i≠0 := by
  fin_cases i
  · by_cases eq : z=0
    · subst z; simp [rowValues,value,slope]
    · simpa [rowValues,value,Ne.symm eq] using eq
  · exact (minus124_values Z).2
  · change (if aeval z f.F=0 then -z*aeval z f.G else aeval z f.F)≠0
    split_ifs with h
    · have hG := (f.own_values h).2.2.1
      have nz : z≠0 := by
        rintro rfl
        have hprod := congrArg (aeval (0:E) : Q[X] →ₐ[Q] E) f.product
        simp [h,quartic,map_ofNat] at hprod
      exact mul_ne_zero (neg_ne_zero.mpr nz) hG
    · exact h
  · exact u_off_branch Z

/-- A root of G is disjoint from F, so both F-Weierstrass points contribute ordinary values. -/
theorem Factors.other_at_G (f : Factors) {x z : E} (Fx : aeval x f.F=0) (Gz : aeval z f.G=0) :
    value z x*value z (-liftCoeff f.a-x)=aeval z f.F :=
  f.other_values Fx (fun Fz => (f.own_values Fz).2.2.1 Gz)

/-- At the F component, the correction in the branch evaluation vanishes in the quotient. -/
theorem Factors.own_squareClass (f : Factors) {z : E} (Z : curve z=0) (Fz : aeval z f.F=0) :
    ∃ h : value z z*value z (-liftCoeff f.a-z)≠0,
      squareClass _ h=squareClass (rowValues f z 2) (rowValues_ne_zero f Z 2) := by
  obtain ⟨_,sep,_,P⟩ := f.own_values Fz
  have s : 2*z+liftCoeff f.a≠0 := fun h => sep (by linear_combination -h)
  have nz := rowValues_ne_zero f Z 2
  have eq : rowValues f z 2= -z*aeval z f.G := if_pos Fz
  have H : value z z*value z (-liftCoeff f.a-z)≠0 := by
    rw [P,←eq]; exact mul_ne_zero nz (pow_ne_zero 2 s)
  exact ⟨H,class_remove_square nz s H (by rwa [eq])⟩

def componentClasses (f : Factors) (z : E) (Z : curve z=0) (i : Fin 4) : SquareClasses E :=
  squareClass _ (rowValues_ne_zero f Z i)

def atFactor (f : Factors) (q : Q[X]) (irr : Irreducible q) (dv : q ∣ quartic X) :
    Fin 4 → SquareClasses (AdjoinRoot q) := by
  letI : Fact (Irreducible q) := ⟨irr⟩
  letI : CharZero (AdjoinRoot q) := charZero_of_injective_algebraMap (algebraMap Q _).injective
  let z := AdjoinRoot.root q
  have D : quartic z=0 := by
    have H := (AdjoinRoot.mk_eq_zero (f:=q)).mpr dv
    rw [←AdjoinRoot.aeval_eq] at H
    simpa [z,quartic,map_ofNat] using H
  exact componentClasses f z (by simp [curve,D])

theorem Factors.coprime (f : Factors) : IsCoprime f.F f.G := by
  apply f.irreducible_F.coprime_iff_not_dvd.mpr
  rintro ⟨q,G⟩
  let : Fact (Irreducible f.F) := ⟨f.irreducible_F⟩
  let : CharZero (AdjoinRoot f.F) := charZero_of_injective_algebraMap (algebraMap Q _).injective
  let z := AdjoinRoot.root f.F
  have H : aeval z f.F=0 := by simp [z]
  exact (f.own_values H).2.2.1 (by rw [G,map_mul,H,zero_mul])

/-- The order G,F is the one used for the last two components of the rows. -/
def Factors.splitQuartic (f : Factors) :
    AdjoinRoot (quartic (X:Q[X])) ≃+* AdjoinRoot f.G × AdjoinRoot f.F := by
  let I := Ideal.span ({f.G}:Set Q[X])
  let J := Ideal.span ({f.F}:Set Q[X])
  have cop : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff _ _).mpr f.coprime.symm
  have eq : Ideal.span ({quartic X}:Set Q[X])=I ⊓ J := by
    rw [←Ideal.mul_eq_inf_of_isCoprime cop,show I*J=Ideal.span {f.G*f.F} from
      Ideal.span_singleton_mul_span_singleton _ _,mul_comm f.G,f.product]
  exact (Ideal.quotEquivOfEq eq).trans (Ideal.quotientInfEquivQuotientProd I J cop)

/-- Actual squareclasses in Q₂, Q₂[X]/G and Q₂[X]/F, in the order of the GP table. -/
def Factors.localRows (f : Factors) (i : Fin 4) :
    SquareClasses Q × SquareClasses (AdjoinRoot f.G) × SquareClasses (AdjoinRoot f.F) :=
  (componentClasses f (0:Q) (by simp [curve]) i,
   atFactor f f.G f.irreducible_G ⟨f.F,by rw [←f.product,mul_comm]⟩ i,
   atFactor f f.F f.irreducible_F ⟨f.G,f.product.symm⟩ i)

theorem Factors.rational_component (f : Factors) (i : Fin 4) : (f.localRows i).1=1 := by
  have squares := f.rational_values_square
  have hF : eval (0:Q) f.F≠0 := by
    intro h
    have B := f.at_product (0:Q)
    change eval 0 f.F * eval 0 f.G = quartic 0 at B
    rw [h,zero_mul] at B
    norm_num [quartic] at B
  have S : IsSquare (rowValues f (0:Q) i) := by
    fin_cases i
    · simp [rowValues,value,slope]
    · simpa [rowValues] using squares.2.1
    · simpa [rowValues,hF] using squares.2.2.1
    · simpa [rowValues] using squares.2.2.2
  obtain ⟨t,T⟩ := S.exists_sq
  have nz := rowValues_ne_zero f (z:=(0:Q)) (by simp [curve]) i
  have nt : t≠0 := by rintro rfl; simp [T] at nz
  change squareClass _ nz=1
  have e := class_remove_square (a:=(1:Q)) one_ne_zero nt nz (by simpa using T)
  apply e.trans
  unfold squareClass
  rw [show Units.mk0 (1:Q) one_ne_zero=(1:Qˣ) from Units.ext rfl,map_one]

#print axioms Factors.own_squareClass
#print axioms Factors.splitQuartic
#print axioms Factors.localRows
#print axioms Factors.rational_component
end
end MagicSquareCenter.MixedDyadicDivisors
