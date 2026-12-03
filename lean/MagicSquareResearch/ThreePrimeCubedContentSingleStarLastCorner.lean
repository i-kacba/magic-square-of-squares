import MagicSquareResearch.ThreePrimeCubedContentSingleStarFreeLine

/-! The exact two-phase curve for 1000/0012/0202. The same signs also
satisfy a univariate condition in the component of the free prime. -/
namespace ThreePrimeResidual.CubedContent.SingleStar.LastCorner
open MagicSquareCenter StageTwo Physical EFEPhaseFibers
open Physical.Binary.ThreeBlock
open Physical.Binary.FourPrime.AllUnit (signedG)
open MagicSquareCenter.Witness.ResidualFourBlock (errors)

def code : ProfileCode := (1000,12,202)

def signs {R : Type*} [Ring R] (σ : Fin 4 → Bool) (j : Fin 4) : R :=
  if σ j then 1 else -1

/-- The determinant with a common nonzero denominator removed. Its four
coefficients `a,b,c,d` are the signs of the four physical directions. -/
def equation {R : Type*} [CommRing R] (x y a b c d : R) : R :=
  (c*x^6*y-a*x^5*y^2-b) * (d*x^6-a*x+b*x^6*y^2) -
  (d*y^2-a*x^5*y^2+b) * (c*y-a*x-b*x^6*y^2)

def powers (rev : Bool) : Fin 4 → ℕ × ℕ :=
  if rev then ![(1,0),(6,2),(0,1),(6,0)] else ![(5,2),(0,0),(6,1),(0,2)]

private def monomial {R : Type*} [CommRing R] (rev : Bool) (x y : R) (j : Fin 4) : R :=
  x^(powers rev j).1*y^(powers rev j).2

private def base (D : PrimeWords) : G := ((star D.a)^2)^6*((star D.b)^2)^2

private theorem powers_strip (D : PrimeWords) (rev : Bool) (j : Fin 4) :
    (if rev then star (stripFree D code.indices true j) else stripFree D code.indices true j) =
      let k := powers rev j
      (D.a^2)^k.1*((star D.a)^2)^(6-k.1)*
        ((D.b^2)^k.2*((star D.b)^2)^(2-k.2)) := by
  cases rev <;> fin_cases j <;>
    norm_num [powers,stripFree,aligned,flipColumns,Coupled.activeRow,Coupled.otherRow,
      retainedGen,code,ProfileCode.indices,profile,exponents,block,star_pow,
      star_mul,star_star,mul_pow,←pow_mul,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem column {R : Type*} [CommRing R] (f : G →+* R)
    (D : PrimeWords) {x y : R}
    (hx : x*(f (star D.a))^2=(f D.a)^2) (hy : y*(f (star D.b))^2=(f D.b)^2)
    (rev : Bool) (j : Fin 4) :
    f (if rev then star (stripFree D code.indices true j) else stripFree D code.indices true j) =
      f (base D)*monomial rev x y j := by
  have cap : ∀ (b : Bool) (j : Fin 4), (powers b j).1 ≤ 6 ∧ (powers b j).2 ≤ 2 := by decide
  obtain ⟨hp,hq⟩ := cap rev j
  let k := powers rev j
  have scalar (v w : R) {n k : ℕ} (bd : k≤n) : (v*w)^k*w^(n-k)=w^n*v^k := by
    rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le bd,mul_comm]
  rw [powers_strip D rev j]
  dsimp only
  simp only [base,monomial,map_mul,map_pow,←hx,←hy]
  rw [scalar x _ hp,scalar y _ hq]
  ring

private theorem signed_column {R : Type*} [CommRing R] (f : G →+* R)
    (D : PrimeWords) {x y : R}
    (hx : x*(f (star D.a))^2=(f D.a)^2) (hy : y*(f (star D.b))^2=(f D.b)^2)
    (σ : Fin 4 → Bool) (rev : Bool) (j : Fin 4) :
    f (if rev then star (signedFree D code.indices true σ j)
       else signedFree D code.indices true σ j) =
      f (base D)*(signs σ j*monomial rev x y j) := by
  have E := column f D hx hy rev j
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true] at E <;>
    cases t : σ j <;>
    simp [signedFree,signedG,signs,t,star_neg,E]

private theorem cross_map {R : Type*} [CommRing R] (f : G →+* R)
    (D : PrimeWords) {x y : R}
    (hx : x*(f (star D.a))^2=(f D.a)^2) (hy : y*(f (star D.b))^2=(f D.b)^2)
    (σ : Fin 4 → Bool) :
    f (cross (signedFree D code.indices true σ)) =
      f (base D)^2*equation x y (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3) := by
  have F (j : Fin 4) := signed_column f D hx hy σ false j
  have R' (j : Fin 4) := signed_column f D hx hy σ true j
  simp only [Bool.false_eq_true,if_false] at F
  simp only [if_true] at R'
  simp only [cross,errors,star_sub,star_add,map_sub,map_add,map_mul,F,R']
  norm_num [equation,monomial,powers,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail]
  ring

/-- This curve is equivalent to the vanishing determinant on both Gaussian
phases. It retains all sign branches and has no additional denominator zeros. -/
theorem determinant_iff_curve (D : PrimeWords) (σ : Fin 4 → Bool) :
    cross (signedFree D code.indices true σ)=0 ↔
      equation (phase D.a) (phase D.b) (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3)=0 := by
  have A := generator_ne D.hp D.na
  have B := generator_ne D.hq D.nb
  have ha : emb (star D.a)≠0 := emb_ne (by simpa using A)
  have hb : emb (star D.b)≠0 := emb_ne (by simpa using B)
  have hx : phase D.a*(emb (star D.a))^2=(emb D.a)^2 := by
    simp only [phase,map_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ ha)
  have hy : phase D.b*(emb (star D.b))^2=(emb D.b)^2 := by
    simp only [phase,map_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hb)
  have E := cross_map emb D hx hy σ
  have nz : emb (base D)≠0 := by
    simp only [base,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha)) (pow_ne_zero _ (pow_ne_zero _ hb))
  constructor
  · intro h
    rw [h,map_zero] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (pow_ne_zero _ nz)
  · intro h
    apply IsFractionRing.injective G K
    rw [E,h,mul_zero,map_zero]

theorem curve_controls (σ : Fin 4 → Bool) :
    equation (1:ℚ) 1 (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3)=0 ∧
    equation (0:ℚ) 2 (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3)≠0 := by
  cases s : σ 0 <;> cases t : σ 1 <;> cases u : σ 2 <;> cases v : σ 3 <;>
    norm_num [equation,signs,s,t,u,v]

/-- At the free-prime component we can require both zero equations, rather
than their determinant. Eliminating the starred phase leaves degree 17. -/
theorem eliminate_star_phase {R : Type*} [CommRing R] {x y a b c d : R}
    (Y : IsUnit y) (C : c^2=1)
    (E : c*x^6*y-a*x^5*y^2-b=0) (F : d*y^2-a*x^5*y^2+b=0) :
    (a*x^5-d)*x^12 = b*(2*a*x^5-d)^2 := by
  have e : (a*x^5-d)*y^2=b := by linear_combination -F
  have f : (c*x^6-(2*a*x^5-d)*y)*y=0 := by linear_combination E+F
  have g : c*x^6=(2*a*x^5-d)*y :=
    sub_eq_zero.mp (Y.mul_left_inj.mp (by simpa using f))
  calc
    (a*x^5-d)*x^12 = (a*x^5-d)*(c*x^6)^2 := by rw [mul_pow,C,one_mul]; ring
    _ = b*(2*a*x^5-d)^2 := by rw [g,mul_pow]; linear_combination (2*a*x^5-d)^2*e

/-- The two split-component equations and their elimination use the phases
of the same Gaussian generators as the characteristic-zero curve. -/
def CornerCongruences (D : PrimeWords) (σ : Fin 4 → Bool) : Prop :=
  let R := ZMod ((D.r^2)^2)
  ∃ (f : G →+* R) (u v : R), f (star (D.c^4))=0 ∧ IsUnit u ∧ IsUnit v ∧
    u*f (star D.a)=f D.a ∧ v*f (star D.b)=f D.b ∧
    let x := u^2
    let y := v^2
    signs σ 2*x^6*y-signs σ 0*x^5*y^2-signs σ 1=0 ∧
    signs σ 3*y^2-signs σ 0*x^5*y^2+signs σ 1=0 ∧
    (signs σ 0*x^5-signs σ 3)*x^12 = signs σ 1*(2*signs σ 0*x^5-signs σ 3)^2

theorem free_prime_equation (D : PrimeWords) (σ : Fin 4 → Bool)
    (line : FitsFreeLine D code.indices true σ) : CornerCongruences D σ := by
  obtain ⟨f,Z,E,F⟩ := free_line_component line
  let R := ZMod ((D.r^2)^2)
  change G →+* R at f
  have ca := ((Nat.coprime_primes D.hr D.hp).mpr D.pr.symm).pow_left 2
  have cb := ((Nat.coprime_primes D.hr D.hq).mpr D.qr.symm).pow_left 2
  obtain ⟨au,ac⟩ := EFERunge.units_at_coprime_norm f (c:=D.a) (by rw [D.na,Int.natAbs_natCast]; exact ca)
  obtain ⟨bu,bc⟩ := EFERunge.units_at_coprime_norm f (c:=D.b) (by rw [D.nb,Int.natAbs_natCast]; exact cb)
  obtain ⟨a,A⟩ := ac
  obtain ⟨b,B⟩ := bc
  let u : R := f D.a * (↑a⁻¹:R)
  let v : R := f D.b * (↑b⁻¹:R)
  have up : IsUnit u := au.mul (a⁻¹).isUnit
  have vp : IsUnit v := bu.mul (b⁻¹).isUnit
  have ueq : u*f (star D.a)=f D.a := by simp [u,←A,mul_assoc]
  have veq : v*f (star D.b)=f D.b := by simp [v,←B,mul_assoc]
  have hx : u^2*(f (star D.a))^2 = (f D.a)^2 := by rw [←mul_pow,ueq]
  have hy : v^2*(f (star D.b))^2 = (f D.b)^2 := by rw [←mul_pow,veq]
  have H (j : Fin 4) := signed_column f D hx hy σ false j
  simp only [Bool.false_eq_true,if_false] at H
  let W := signedFree D code.indices true σ
  have E' : f (base D)*(signs σ 2*(u^2)^6*(v^2)-signs σ 0*(u^2)^5*(v^2)^2-signs σ 1)=0 := by
    change f (errors W).1=0 at E
    simp only [W,errors,map_sub,H] at E
    norm_num [monomial,powers,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] at E
    linear_combination E
  have F' : f (base D)*(signs σ 3*(v^2)^2-signs σ 0*(u^2)^5*(v^2)^2+signs σ 1)=0 := by
    change f (errors W).2=0 at F
    simp only [W,errors,map_add,map_sub,H] at F
    norm_num [monomial,powers,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] at F
    linear_combination F
  have unit : IsUnit (f (base D)) := by
    simp only [base,map_mul,map_pow,←A,←B]
    exact ((a.isUnit.pow 2).pow 6).mul ((b.isUnit.pow 2).pow 2)
  have e : signs σ 2*(u^2)^6*(v^2)-signs σ 0*(u^2)^5*(v^2)^2-signs σ 1=0 :=
    unit.mul_right_inj.mp (by simpa using E')
  have f' : signs σ 3*(v^2)^2-signs σ 0*(u^2)^5*(v^2)^2+signs σ 1=0 :=
    unit.mul_right_inj.mp (by simpa using F')
  have c : (signs σ 2 : R)^2=1 := by cases t : σ 2 <;> simp [signs,t]
  exact ⟨f,u,v,Z,up,vp,ueq,veq,e,f',eliminate_star_phase (vp.pow 2) c e f'⟩

theorem phases_off_axes (D : PrimeWords) :
    phase D.a*phase D.b≠1 ∧ phase D.a*phase D.b≠ -1 :=
  EFEPhaseTorus.off_axes D.hp D.hq D.pq D.po D.na D.nb

/-- An arithmetic representative forces a point of the exact signed curve
and both split-component equations for the same signs. -/
theorem arithmetic_corner (D : PrimeWords) (L : HasLayout D code.indices) :
    ∃ σ, FitsFreeLine D code.indices true σ ∧
      equation (phase D.a) (phase D.b) (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3)=0 ∧
      CornerCongruences D σ := by
  obtain ⟨σ,H⟩ := free_line_of_layout D (I:=code.indices) (by decide) true (by decide) L
  exact ⟨σ,H,(determinant_iff_curve D σ).mp (cross_of_free_line H),free_prime_equation D σ H⟩

theorem square_corner_curve (D : PrimeWords)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (_lines : Lines g s)
    (fit : Fits (words D code.indices) (g 0 0-g 1 1) (g 0 2-g 1 1)) :
    ∃ σ, FitsFreeLine D code.indices true σ ∧
      equation (phase D.a) (phase D.b) (signs σ 0) (signs σ 1) (signs σ 2) (signs σ 3)=0 ∧
      CornerCongruences D σ :=
  arithmetic_corner D (MagicNumbers.layout_of_fits fit)

#print axioms determinant_iff_curve
#print axioms curve_controls
#print axioms eliminate_star_phase
#print axioms free_prime_equation
#print axioms phases_off_axes
#print axioms square_corner_curve
end ThreePrimeResidual.CubedContent.SingleStar.LastCorner
