import MagicSquareResearch.FourPrimeAllUnitCatalogue
import MagicSquareResearch.FourPrimeAllUnitDyadic

/-! Eliminating the unknown Gaussian block from both edge equations. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
open MagicSquareCenter

def area (S T : G) : ℤ := S.re*T.im-S.im*T.re

/-- Two differences of three projected words must be parallel before
multiplication by the (nonzero) missing block. -/
theorem parallel_differences {P : G} (nz : P≠0) {B : Fin 4 → G} {x y : ℤ}
    (h : ∀ j, (P*B j).im=directions x y j) :
    area (B 2-B 0-B 1) (B 3-B 0+B 1)=0 := by
  let S := B 2-B 0-B 1
  let T := B 3-B 0+B 1
  have E : P.re*S.im+P.im*S.re=0 := by
    have V : (P*S).im=0 := by simp [S,mul_sub,Zsqrtd.im_sub,h,directions]
    simpa [Zsqrtd.im_mul] using V
  have F : P.re*T.im+P.im*T.re=0 := by
    have V : (P*T).im=0 := by simp [T,mul_add,mul_sub,Zsqrtd.im_add,Zsqrtd.im_sub,h,directions]
    simpa [Zsqrtd.im_mul] using V
  change area S T=0
  by_cases z : P.re=0
  · have ne : P.im≠0 := fun eq => nz (by ext <;> assumption)
    have s : S.re=0 := (mul_eq_zero.mp (by simpa [z] using E)).resolve_left ne
    have t : T.re=0 := (mul_eq_zero.mp (by simpa [z] using F)).resolve_left ne
    simp [area,s,t]
  · apply (mul_eq_zero.mp (show P.re * area S T=0 from ?_)).resolve_left z
    unfold area
    linear_combination S.re*F-T.re*E

def residual (a b c : G) (k : Fin 8) : G :=
  side (bits k 1) (a^4) * side (bits k 2) (b^4) * side (bits k 3) (c^4)

private theorem side_mul' (s : Bool) (x y : G) : side s (x*y)=side s x*side s y := by
  cases s <;> simp [side,star_mul,mul_comm]
private theorem side_pow' (s : Bool) (x : G) : side s (x^4)=(side s x)^4 := by
  cases s <;> simp [side,star_pow]

/-- Orient the entire column so the fourth prime uses its chosen generator.
The other three signs may change together under this operation. -/
theorem strip_fourth (a : Fin 4 → G) (v : Col) (pure : ∀ i, v i≠1) :
    ∃ k : Fin 8, |((a 3)^4 * residual (a 0) (a 1) (a 2) k).im|=|offset (word a v)| := by
  let s (i : Fin 4) := decide (v i=2)
  let t (i : Fin 4) := !(s 3 ^^ s i)
  have pick (i) : side (s 3) (side (s i) (a i))=side (t i) (a i) := by
    cases l : s 3 <;> cases r : s i <;> simp [t,l,r,side]
  let k := pack (t 0) (t 1) (t 2)
  have bitsK : bits k=![false,t 0,t 1,t 2] :=
    (by decide : ∀ a b c, bits (pack a b c)=![false,a,b,c]) _ _ _
  have eq : side (s 3) ((halfWord a v)^4)= (a 3)^4*residual (a 0) (a 1) (a 2) k := by
    rw [side_pow',halfWord,Fin.prod_univ_four]
    change (side (s 3) (side (s 0) (a 0)*side (s 1) (a 1)*side (s 2) (a 2)*side (s 3) (a 3)))^4=_
    simp only [side_mul',pick,mul_pow,residual,bitsK,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_zero,←side_pow']
    have last : t 3=true := by simp [t]
    rw [last]
    change _ = (a 3)^4*(side (t 0) ((a 0)^4)*side (t 1) ((a 1)^4)*side (t 2) ((a 2)^4))
    change side (t 0) ((a 0)^4)*side (t 1) ((a 1)^4)*side (t 2) ((a 2)^4)*(a 3)^4=_
    ac_rfl
  refine ⟨k,?_⟩
  rw [←eq,offset,←halfWord_sq a pure,←pow_mul]
  cases s 3 <;> simp only [side,Bool.false_eq_true,if_false,if_true,Zsqrtd.im_star,abs_neg]

def signedG (s : Bool) (z : G) := if s then z else -z

/-- A single choice of signs presents the four physical displacements
after removal of the fourth prime. -/
theorem stripped_layout {e : ℕ} {a M x y} (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    ∃ (k : Fin 4 → Fin 8) (s : Fin 4 → Bool), Function.Injective k ∧
      let F j := signedG (s j) (residual (a 0) (a 1) (a 2) (k j))
      ∀ j, ((a 3)^4 * F j).im=directions x y j := by
  choose k h using fun j => strip_fourth a (M j) (pure j)
  let B j := residual (a 0) (a 1) (a 2) (k j)
  let P := (a 3)^4
  have lift (j) : ∃ s : Bool, (P*signedG s (B j)).im=directions x y j := by
    rcases abs_eq_abs.mp ((h j).trans (S j)) with pos|neg
    · exact ⟨true,pos⟩
    · exact ⟨false,by simpa [signedG,mul_neg,Zsqrtd.im_neg] using congrArg Neg.neg neg⟩
  choose s hs using lift
  refine ⟨k,s,?_,hs⟩
  intro i j eq
  apply (MagicNumbers.magnitudes_of_fits distinct S.fits).2
  change |offset (word a (M i))|=|offset (word a (M j))|
  rw [←h i,←h j,eq]

/-- The area of the two three-term differences vanishes before the unknown
block is inserted. -/
theorem three_factor_equation {e p a M x y} (H : Support e p) (A : Factors p a) (S : Aligned a M x y)
    (distinct : (grid ((e:ℤ)^2) x y).Injective2) (pure : ∀ j i, M j i≠1) :
    ∃ (k : Fin 4 → Fin 8) (s : Fin 4 → Bool), Function.Injective k ∧
      let F j := signedG (s j) (residual (a 0) (a 1) (a 2) (k j))
      area (F 2-F 0-F 1) (F 3-F 0+F 1)=0 := by
  obtain ⟨k,s,inj,h⟩ := stripped_layout S distinct pure
  have nz : (a 3)^4≠0 := pow_ne_zero _ (by
    intro eq
    have N := A.norm 3
    rw [eq] at N
    exact (H.prime 3).ne_zero (by exact_mod_cast (show (0:ℤ)=p 3 from N).symm))
  exact ⟨k,s,inj,parallel_differences nz h⟩

#print axioms stripped_layout
#print axioms parallel_differences
#print axioms three_factor_equation
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit
