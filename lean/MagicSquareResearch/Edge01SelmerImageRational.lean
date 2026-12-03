import MagicSquareResearch.Edge01SelmerImageRationalPlaces
import MagicSquareResearch.EdgeOtherJacobiansFullTwo

/-! The seven rational global coordinates of the actual Edge01 evaluation. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational

open Edge01Abel Edge01SelmerRank Edge01SelmerImage
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open Multiplicative
noncomputable section

abbrev Bits := Fin 7 → ZMod 2
def places : Fin 7 → ℕ := Fin.cons 0 primes
def generators : Fin 7 → ℚ := ![-1,2,3,5,7,11,17]
theorem generator_ne (i : Fin 7) : generators i≠0 := by fin_cases i <;> decide
def generator (i : Fin 7) : SquareClasses ℚ := squareClass _ (generator_ne i)

open Lean Elab Term in
elab "rationalFullTwo%" field:ident : term => do
  let name := mkPrivateNameCore `MagicSquareResearch.EdgeOtherJacobiansFullTwo
    (`MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians.FullTwo ++ field.getId)
  unless (← getEnv).contains name do throwError "Missing FullTwo declaration {name}"
  return mkConst name

abbrev fullGlobalBasis := rationalFullTwo% globalBasis

/-- Literal equality with the first seven columns of the certificate. -/
theorem fullTwo_rational_columns : fullGlobalBasis.take 7=
    List.ofFn (fun i => (generators i,((1:ℚ),(0:ℚ)),((1:ℚ),(0:ℚ)))) := by decide +kernel

/-- The arithmetic bit uses the unbounded valuation of a rational representative. -/
def bitValue (p : ℕ) (q : ℚ) : ZMod 2 :=
  if p=0 then (if q<0 then 1 else 0) else (padicValRat p q : ZMod 2)

private theorem bits_mul (p : ℕ) (hp : p=0 ∨ p.Prime) {q r : ℚ} (qn : q≠0) (rn : r≠0) :
    bitValue p (q*r)=bitValue p q+bitValue p r := by
  rcases hp with rfl|hp
  · rcases lt_or_gt_of_ne qn with hq|hq <;> rcases lt_or_gt_of_ne rn with hr|hr
    · simp [bitValue,hq,hr,(mul_pos_of_neg_of_neg hq hr).not_gt]; decide
    · simp [bitValue,hq,hr.not_gt,mul_neg_of_neg_of_pos hq hr]
    · simp [bitValue,hq.not_gt,hr,mul_neg_of_pos_of_neg hq hr]
    · simp [bitValue,hq.not_gt,hr.not_gt,(mul_pos hq hr).not_gt]
  · let _ : Fact p.Prime := ⟨hp⟩
    simp [bitValue,hp.ne_zero,padicValRat.mul qn rn]

private def onUnits (p : ℕ) (hp : p=0 ∨ p.Prime) : ℚˣ →* Multiplicative (ZMod 2) where
  toFun x := ofAdd (bitValue p x)
  map_one' := by apply congrArg ofAdd; simp [bitValue]
  map_mul' x y := congrArg ofAdd (bits_mul p hp x.ne_zero y.ne_zero)

private theorem square_trivial : ∀ y : Multiplicative (ZMod 2), y^2=1 := by decide +kernel

private theorem squares_in_kernel (p : ℕ) (hp : p=0 ∨ p.Prime) :
    (powMonoidHom (α:=ℚˣ) 2).range ≤ (onUnits p hp).ker := by
  intro y hy
  obtain ⟨x,hx⟩ := hy
  change x^2=y at hx
  change onUnits p hp y=1
  rw [←hx,map_pow,square_trivial]

def character (p : ℕ) (hp : p=0 ∨ p.Prime) : SquareClasses ℚ →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ (onUnits p hp) (squares_in_kernel p hp)

theorem character_value (p : ℕ) (hp : p=0 ∨ p.Prime) {q : ℚ} (qn : q≠0) :
    (character p hp (squareClass q qn)).toAdd=bitValue p q := rfl

theorem place_ok (i : Fin 7) : places i=0 ∨ (places i).Prime := by
  fin_cases i <;> decide

def coordinates (c : SquareClasses ℚ) : Bits := fun i => (character (places i) (place_ok i) c).toAdd
def basisProduct {A : Type*} [CommMonoid A] {n : ℕ} (a : Fin n → A) (b : Fin n → ZMod 2) : A :=
  ∏ i, a i ^ (b i).val
def decode (b : Bits) : SquareClasses ℚ := basisProduct generator b

theorem read_generator (j i : Fin 7) :
    coordinates (generator i) j = if j=i then 1 else 0 := by
  change bitValue (places j) (generators i)=_
  fin_cases j <;> fin_cases i <;> decide +kernel

/-- Reading a product of classes is the binary sum of the selected columns. -/
theorem read_product {A : Type*} [CommMonoid A] {n : ℕ} (f : A →* Multiplicative (ZMod 2))
    (a : Fin n → A) (b : Fin n → ZMod 2) :
    (f (basisProduct a b)).toAdd=∑ i, b i*(f (a i)).toAdd := by
  simp only [basisProduct,map_prod,map_pow,toAdd_prod,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem coordinates_decode (b : Bits) : coordinates (decode b)=b := by
  funext j
  change ((character (places j) (place_ok j)) (basisProduct generator b)).toAdd=_
  rw [read_product]
  change ∑ i, b i*coordinates (generator i) j=_
  simp [read_generator]

def Supported (c : SquareClasses ℚ) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), (∀ i, primes i≠p) → (character p (.inr hp) c).toAdd=0

theorem decode_supported (b : Bits) : Supported (decode b) := by
  intro p hp outside
  change ((character p (.inr hp)) (basisProduct generator b)).toAdd=0
  rw [read_product]
  apply Finset.sum_eq_zero
  intro i _
  suffices h : (character p (.inr hp) (generator i)).toAdd=0 by rw [h,mul_zero]
  change bitValue p (generators i)=0
  refine Fin.cases (motive:=fun k => bitValue p (generators k)=0) ?_ ?_ i
  · simp [generators,bitValue,hp.ne_zero]
  · intro i
    have eq : generators i.succ=(primes i:ℚ) := by fin_cases i <;> rfl
    rw [eq,bitValue,if_neg hp.ne_zero,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
      (fun h => outside i ((Nat.prime_dvd_prime_iff_eq hp (prime_at i)).mp h).symm)]
    simp

private theorem characters_separate {c : SquareClasses ℚ}
    (sign : (character 0 (.inl rfl) c).toAdd=0)
    (vals : ∀ p : ℕ, ∀ hp : p.Prime, (character p (.inr hp) c).toAdd=0) : c=1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ c
  change bitValue 0 (x:ℚ)=0 at sign
  have pos : 0<(x:ℚ) := by
    rcases lt_or_gt_of_ne x.ne_zero with h|h
    · simp [bitValue,h] at sign
    · exact h
  have mx : Units.mk0 (x:ℚ) x.ne_zero=x := Units.ext rfl
  rw [←mx] at ⊢
  apply Edge01SelmerImageNorm.squareClass_of_square x.ne_zero
  apply square_of_positive_even pos
  intro p hp
  have h := vals p hp
  change bitValue p (x:ℚ)=0 at h
  simpa only [bitValue,if_neg hp.ne_zero,ZMod.intCast_eq_zero_iff_even] using h

theorem decode_coordinates {c : SquareClasses ℚ} (hc : Supported c) : decode (coordinates c)=c := by
  let d := decode (coordinates c)
  have read : coordinates d=coordinates c := coordinates_decode _
  apply div_eq_one.mp
  apply characters_separate
  · change (character (places 0) (place_ok 0) (d/c)).toAdd=0
    rw [map_div,toAdd_div,sub_eq_zero]
    exact congrFun read 0
  · intro p hp
    rw [map_div,toAdd_div,sub_eq_zero]
    by_cases inside : ∃ i, primes i=p
    · obtain ⟨i,rfl⟩ := inside
      exact congrFun read i.succ
    · have h : ∀ i, primes i≠p := by simpa using inside
      exact (decode_supported _ p hp h).trans (hc p hp h).symm

def supportedEquiv : {c : SquareClasses ℚ // Supported c} ≃ Bits where
  toFun c := coordinates c.val
  invFun b := ⟨decode b,decode_supported b⟩
  left_inv c := Subtype.ext (decode_coordinates c.property)
  right_inv := coordinates_decode

theorem supported_of_good {c : Additive (SquareClasses ℚ)} (good : UnramifiedAtGoodPlaces c) :
    Supported c.toMul := by
  intro p hp outside
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α:=ℚˣ) 2).range c.toMul
  have eq : Units.mk0 (x:ℚ) x.ne_zero=x := Units.ext rfl
  have hx : squareClass (x:ℚ) x.ne_zero=c.toMul := (congrArg (QuotientGroup.mk' _) eq).trans hx
  have H := even_off_support good x.ne_zero (congrArg Additive.ofMul hx) hp outside
  rw [←hx,character_value,bitValue,if_neg hp.ne_zero,ZMod.intCast_eq_zero_iff_even]
  exact H

theorem actual_coordinates (G : DivisorClass) :
    ∃! b : Bits, decode b=(etaleEvaluation G).1.toMul := by
  refine ⟨coordinates _,decode_coordinates (supported_of_good (etaleEvaluation_good G).1),?_⟩
  intro b h
  rw [←h,coordinates_decode]

theorem coordinates_of_representative (G : DivisorClass) (q : ℚ) (qn : q≠0)
    (h : Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1) :
    coordinates (etaleEvaluation G).1.toMul=fun i => bitValue (places i) q := by
  rw [←h]
  rfl

theorem supported_card : Nat.card {c : SquareClasses ℚ // Supported c}=128 := by
  rw [Nat.card_congr supportedEquiv,Nat.card_eq_fintype_card]
  decide +kernel

#print axioms supportedEquiv
#print axioms actual_coordinates
#print axioms coordinates_of_representative
#print axioms supported_card
#print axioms fullTwo_rational_columns
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational
