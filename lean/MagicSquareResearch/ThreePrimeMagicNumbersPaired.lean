import MagicSquareResearch.ThreePrimeResidualAuditReduction
import Mathlib.Data.Complex.Basic

/-! The exact 3:4 product relation for the four CFF/EFF rows, in the
rational Gaussian subgroup of the complex unit circle. -/
namespace ThreePrimeResidual.MagicNumbers
open Audit

inductive Paired where
  | cffCross | cffLike | effCross | effLike
  deriving DecidableEq

def Paired.name : Paired → String
  | .cffCross => "I0:0000/0011/0101"
  | .cffLike => "I0:0000/0101/0110"
  | .effCross => "I2:0000/0011/0101"
  | .effLike => "I2:0000/0101/0110"

def Paired.indices : Paired → Fin 4 → Fin 4
  | .cffCross => ![0,3,1,2]
  | .cffLike => ![0,1,2,3]
  | .effCross => ![2,1,0,3]
  | .effLike => ![2,3,0,1]

theorem indices_injective (m : Paired) : Function.Injective m.indices := by
  cases m <;> decide

private def pweights : Paired → Fin 3 → Fin 4 → ℤ
  | .cffCross => ![![-1,-2,-2,-2],![-1,-1,1,1],![-1,1,-1,1]]
  | .cffLike => ![![-1,-2,-2,-2],![-1,1,-1,1],![-1,1,1,-1]]
  | .effCross => ![![-2,-2,-1,-2],![-1,-1,1,1],![-1,1,-1,1]]
  | .effLike => ![![-2,-2,-1,-2],![-1,1,-1,1],![-1,1,1,-1]]

private theorem paired_weights (m : Paired) : namedWeights m.name = pweights m := by
  funext i j
  cases m <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem paired_word_products (m : Paired) (a b c : G) :
    let w := namedWord m.name a b c
    w (m.indices 0)*w (m.indices 1) = a*(star a)^7*(b*star b)^2*(c*star c)^2 ∧
    w (m.indices 2)*w (m.indices 3) = (star a)^8*(b*star b)^2*(c*star c)^2 := by
  dsimp only
  rw [show namedWord m.name a b c = (fun j =>
    factor a 2 (pweights m 0 j)*factor b 1 (pweights m 1 j)*factor c 1 (pweights m 2 j)) by
      funext j
      rw [namedWord,paired_weights]]
  cases m <;> constructor <;>
    norm_num [Paired.indices,pweights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem paired_word_norm (m : Paired) (a b c : G) (j : Fin 4) :
    normZ (namedWord m.name a b c j) = normZ a^4 * normZ b^2 * normZ c^2 := by
  rw [namedWord,paired_weights]
  cases m <;> fin_cases j <;>
    norm_num [pweights,factor,Int.toNat,Matrix.cons_val_two,Matrix.cons_val_three,normZ_mul,
      normZ_pow,normZ_star] <;>
    simp [show normZ a * normZ a^3 = normZ a^4 by ring]

def gauss : G →+* ℂ := Zsqrtd.lift ⟨Complex.I, by norm_num [Complex.I_mul_I]⟩

theorem gauss_apply (z : G) : gauss z=(z.re:ℂ)+(z.im:ℂ)*Complex.I := rfl

theorem gauss_re (z : G) : (gauss z).re = z.re := by
  rw [gauss_apply]
  simp [Complex.mul_re]

theorem gauss_im (z : G) : (gauss z).im = z.im := by
  rw [gauss_apply]
  simp [Complex.mul_im]

theorem gauss_norm (z : G) : gauss z * gauss (star z) = (normZ z:ℂ) := by
  have H : ((normZ z:ℤ):G) = z*star z := by rw [normZ_eq,Zsqrtd.norm_eq_mul_conj]
  simpa only [map_intCast,map_mul] using (congrArg gauss H).symm

noncomputable def direction (e : ℕ) (w : G) : ℂ := (gauss w / (e:ℂ))^2

theorem direction_im (e : ℕ) (w : G) : (direction e w).im = (offset w : ℝ)/(e:ℝ)^2 := by
  unfold direction
  rw [div_pow,←map_pow,←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.div_ofReal_im,gauss_im]
  rfl

def CircleSquare (u : ℂ) : Prop :=
  ∃ x y : ℚ, x^2+y^2=1 ∧ u=((x:ℂ)+(y:ℂ)*Complex.I)^2

theorem direction_circle_square {e : ℕ} (he : e≠0) {w : G}
    (hn : normZ w=(e:ℤ)^2) : CircleSquare (direction e w) := by
  have heq : (e:ℚ)≠0 := by exact_mod_cast he
  refine ⟨(w.re:ℚ)/e,(w.im:ℚ)/e,?_,?_⟩
  · have H : (w.re:ℚ)^2+(w.im:ℚ)^2=(e:ℚ)^2 := by
      exact_mod_cast (show w.re^2+w.im^2=(e:ℤ)^2 from hn)
    rw [div_pow,div_pow,←add_div,H,div_self (pow_ne_zero _ heq)]
  · unfold direction
    rw [gauss_apply]
    push_cast
    congr 1
    ring

/-- The two pairs have products T³ and T⁴, with the same T.
The pairs are crossed or like as recorded by the finite index map. -/
theorem paired_products_in_mean (m : Paired) {p q r e : ℕ}
    (he : e=p^2*q*r) (hp : p≠0) (hq : q≠0) (hr : r≠0)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    let u := fun j => direction e (namedWord m.name a b c j)
    let R := gauss (star a)/gauss a
    u (m.indices 0)*u (m.indices 1)=R^6 ∧
    u (m.indices 2)*u (m.indices 3)=R^8 := by
  dsimp only
  have hn : gauss a * gauss (star a) = (p:ℂ) := by rw [gauss_norm,na,Int.cast_natCast]
  have hnb : gauss b * gauss (star b) = (q:ℂ) := by rw [gauss_norm,nb,Int.cast_natCast]
  have hnc : gauss c * gauss (star c) = (r:ℂ) := by rw [gauss_norm,nc,Int.cast_natCast]
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast hq
  have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr
  have ha0 := left_ne_zero_of_mul (hn.symm ▸ hp0 : gauss a*gauss (star a)≠0)
  have hb0 := right_ne_zero_of_mul (hn.symm ▸ hp0 : gauss a*gauss (star a)≠0)
  have hec : (e:ℂ) = (gauss a * gauss (star a))^2*(q:ℂ)*(r:ℂ) := by
    rw [hn,he]
    push_cast
    rfl
  let w := namedWord m.name a b c
  obtain ⟨L,R⟩ := paired_word_products m a b c
  have Left : (gauss (w (m.indices 0))/(e:ℂ))*(gauss (w (m.indices 1))/(e:ℂ)) =
      (gauss (star a)/gauss a)^3 := by
    rw [div_mul_div_comm,←map_mul,show w (m.indices 0)*w (m.indices 1)=_ from L]
    simp only [map_mul,map_pow,hnb,hnc,hec]
    field_simp [ha0,hb0,hq0,hr0]
  have Right : (gauss (w (m.indices 2))/(e:ℂ))*(gauss (w (m.indices 3))/(e:ℂ)) =
      (gauss (star a)/gauss a)^4 := by
    rw [div_mul_div_comm,←map_mul,show w (m.indices 2)*w (m.indices 3)=_ from R]
    simp only [map_mul,map_pow,hnb,hnc,hec]
    field_simp [ha0,hb0,hq0,hr0]
  constructor
  · change (gauss (w (m.indices 0))/(e:ℂ))^2*(gauss (w (m.indices 1))/(e:ℂ))^2 = _
    rw [←mul_pow,Left,←pow_mul] <;> rfl
  · change (gauss (w (m.indices 2))/(e:ℂ))^2*(gauss (w (m.indices 3))/(e:ℂ))^2 = _
    rw [←mul_pow,Right,←pow_mul] <;> rfl

theorem paired_product_relation (m : Paired) {p q r e : ℕ}
    (he : e=p^2*q*r) (hp : p≠0) (hq : q≠0) (hr : r≠0)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    let u := fun j => direction e (namedWord m.name a b c j)
    (u (m.indices 0)*u (m.indices 1))^4 = (u (m.indices 2)*u (m.indices 3))^3 := by
  obtain ⟨L,R⟩ := paired_products_in_mean m he hp hq hr na nb nc
  dsimp only
  rw [L,R,←pow_mul,←pow_mul] <;> rfl

#print axioms paired_word_products
#print axioms paired_word_norm
#print axioms direction_circle_square
#print axioms direction_im
#print axioms paired_products_in_mean
#print axioms paired_product_relation
end ThreePrimeResidual.MagicNumbers

