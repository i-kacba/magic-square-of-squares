import MagicSquareResearch.EFEProjectiveBridge

/-! The two middle-prime directions in the D(-,+,+) reduction at seven. -/
namespace ThreePrimeResidual.EFEDEffective
open FullPrime EFEFullPrime EFEProjective

private abbrev F := ZMod 7
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def sumError {R : Type*} [CommRing R] (z : Fin 4 → Quad R) :=
  z 0 - z 1 - z 2
private def diffError {R : Type*} [CommRing R] (z : Fin 4 → Quad R) :=
  z 0 + z 1 - z 3
private def project {R : Type*} [CommRing R] (x y : Quad R) : R :=
  x.re*y.im-x.im*y.re

private theorem full_table : ∀ A B C : Option F,
    let a := representative A
    let b := representative B
    let c := representative C
    let z := columns true a c
    project (b^4) (sumError z) = 0 → project (b^4) (diffError z) = 0 →
    (((a^4).im = 0 ∧ (b^4).im = 0 ∧ (c^4).im = 0) ∨
      ((a^4).re = 0 ∧ (b^4).re = 0 ∧ (c^4).re = 0)) ∧
    (((a*c)^2).im = 0 ∨ ((a*c)^2).re = 0) := by
  decide +kernel

/-- All three Gaussian generators enter the signed test. Their fourth powers
reduce to the same axis, and the product phase reduces to an axis. -/
theorem full_d_mod7 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    {a b c : G} (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (hS : proj (b^4) (errorPlus (strippedColumn .D a c) true false) = 0)
    (hT : proj (b^4) (errorMinus (strippedColumn .D a c) true false) = 0) :
    ((((a^4).im : ZMod 7) = 0 ∧ ((b^4).im : ZMod 7) = 0 ∧ ((c^4).im : ZMod 7) = 0) ∨
      (((a^4).re : ZMod 7) = 0 ∧ ((b^4).re : ZMod 7) = 0 ∧ ((c^4).re : ZMod 7) = 0)) ∧
    ((((a*c)^2).im : ZMod 7) = 0 ∨ (((a*c)^2).re : ZMod 7) = 0) := by
  obtain ⟨x,A,hx,eA⟩ := normalize_projective (reduce_ne_zero_of_prime_norm (l := 7) (by decide) hp na)
  obtain ⟨y,C,hy,eC⟩ := normalize_projective (reduce_ne_zero_of_prime_norm (l := 7) (by decide) hr nc)
  obtain ⟨w,B,hw,eB⟩ := normalize_projective (reduce_ne_zero_of_prime_norm (l := 7) (by decide) hq nb)
  have fB : (reduce 7 b)^4 = scalar (w^4)*(representative B)^4 := by
    rw [eB,mul_pow,←map_pow]
  let z := strippedColumn Pattern.D a c
  have E (j : Fin 4) : reduce 7 (z j) =
      scalar (x^8*y^4)*columns true (representative A) (representative C) j := by
    rw [show z j = strippedColumn (pattern true) a c j by rfl,reduce_column,eA,eC,columns_scale]
  have lift_proj (W : G) (hW : proj (b^4) W = 0) :
      project ((reduce 7 b)^4) (reduce 7 W)=0 := by
    have H : ((star (b^4)*W).im : F) = 0 := by
      simpa only [proj,Int.cast_zero] using congrArg (fun v : ℤ => (v : F)) hW
    rw [← reduce_im,map_mul,reduce_star,map_pow] at H
    simpa only [project,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,
      zero_mul,add_zero,neg_mul,sub_eq_add_neg] using H
  have hs := lift_proj _ hS
  have ht := lift_proj _ hT
  change project ((reduce 7 b)^4) (reduce 7 (errorPlus z true false)) = 0 at hs
  change project ((reduce 7 b)^4) (reduce 7 (errorMinus z true false)) = 0 at ht
  simp only [project,fB,errorPlus,errorMinus,signed,if_true,Bool.false_eq_true,if_false,map_sub,map_add,
    map_neg,E,QuadraticAlgebra.re_sub,QuadraticAlgebra.re_add,QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_add,QuadraticAlgebra.im_sub,QuadraticAlgebra.im_neg,scalar_re,scalar_im] at hs ht
  have nz : w^4*(x^8*y^4) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hw) (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
  have hs' : project ((representative B)^4) (sumError (columns true (representative A) (representative C))) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left nz
    simp only [project,sumError,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
    linear_combination hs
  have ht' : project ((representative B)^4) (diffError (columns true (representative A) (representative C))) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left nz
    simp only [project,diffError,QuadraticAlgebra.re_sub,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_sub,QuadraticAlgebra.im_add]
    linear_combination ht
  obtain ⟨axes,hc⟩ := full_table A B C hs' ht'
  have e4 {g : G} {u : F} {L : Option F} (h : reduce 7 g = scalar u * representative L) :
      reduce 7 (g^4) = scalar (u^4)*(representative L)^4 := by
    rw [map_pow,h,mul_pow,←map_pow]
  have e2 : reduce 7 ((a*c)^2) = scalar ((x*y)^2)*(representative A * representative C)^2 := by
    rw [map_pow,map_mul,eA,eC,show scalar x * representative A * (scalar y * representative C) =
      (scalar x * scalar y)*(representative A * representative C) by ring, ←map_mul,mul_pow,←map_pow]
  constructor
  · rcases axes with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · left
      simp only [← reduce_im, e4 eA, e4 eB, e4 eC, scalar_im, ha,hb,hc,mul_zero, true_and]
    · right
      simp only [← reduce_re, e4 eA, e4 eB, e4 eC, scalar_re, ha,hb,hc,mul_zero, true_and]
  · rcases hc with h | h
    · exact Or.inl (by rw [←reduce_im,e2,scalar_im,h,mul_zero])
    · exact Or.inr (by rw [←reduce_re,e2,scalar_re,h,mul_zero])

#print axioms full_d_mod7
end ThreePrimeResidual.EFEDEffective
