import MagicSquareResearch.FourPrimeAllUnitOrbit
import Mathlib.Data.Rat.Lemmas

/-! The two signs of the physical edges give a binary quadratic form.
Its discriminant is a square on each of the two complementary prime pairs. -/
namespace ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

open MagicSquareCenter
noncomputable section

/-- The projections after the Hadamard matrix is oriented with an all-plus
first column and with the corner pair first. -/
def projections (P Q R S : G) : Fin 4 → ℤ :=
  ![(P*R).im,(P*star R).im,(Q*S).im,(Q*star S).im]

def discriminant (P Q : G) : ℤ := (P.re^2-P.im^2)^2-(Q.re*Q.im)^2

private theorem scaled_square {h z d : ℚ} (dn : d≠0) (E : h^2=z*d^2) : IsSquare z := by
  refine ⟨h/d,?_⟩
  rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 dn)]
  exact E.symm

private theorem conic_square {a b r s t u : ℚ} (nz : a≠0 ∨ b≠0)
    (N : r^2+s^2=t^2+u^2)
    (H : (a*r+b*s)^2*u^2+(a*r-b*s)^2*t^2=(a^2+b^2)*t^2*u^2) :
    IsSquare ((r^2-s^2)^2-(t*u)^2) := by
  by_cases tn : t=0
  · rw [tn,zero_mul,zero_pow (by decide : 2≠0),sub_zero]
    exact ⟨r^2-s^2,pow_two _⟩
  by_cases un : u=0
  · rw [un,mul_zero,zero_pow (by decide : 2≠0),sub_zero]
    exact ⟨r^2-s^2,pow_two _⟩
  let A := r^2*(t^2+u^2)-t^2*u^2
  let B := r*s*(u^2-t^2)
  let C := s^2*(t^2+u^2)-t^2*u^2
  have E : A*a^2+2*B*a*b+C*b^2=0 := by
    dsimp [A,B,C]
    linear_combination H
  have D : B^2-A*C=t^2*u^2*((r^2-s^2)^2-(t*u)^2) := by
    dsimp [A,B,C]
    calc
      _ = t^2*u^2*((r^2+s^2)*(t^2+u^2)-4*r^2*s^2-t^2*u^2) := by ring
      _ = _ := by rw [←N]; ring
  rcases nz with an|bn
  · have F : (C*b+B*a)^2=a^2*(B^2-A*C) := by linear_combination C*E
    rw [D,show a^2*(t^2*u^2*((r^2-s^2)^2-(t*u)^2))=
      ((r^2-s^2)^2-(t*u)^2)*(a*t*u)^2 by ring] at F
    exact scaled_square (mul_ne_zero (mul_ne_zero an tn) un) F
  · have F : (A*a+B*b)^2=b^2*(B^2-A*C) := by linear_combination A*E
    rw [D,show b^2*(t^2*u^2*((r^2-s^2)^2-(t*u)^2))=
      ((r^2-s^2)^2-(t*u)^2)*(b*t*u)^2 by ring] at F
    exact scaled_square (mul_ne_zero (mul_ne_zero bn tn) un) F

private theorem conic_square_int {a b r s t u : ℤ} (nz : a≠0 ∨ b≠0)
    (N : r^2+s^2=t^2+u^2)
    (H : (a*r+b*s)^2*u^2+(a*r-b*s)^2*t^2=(a^2+b^2)*t^2*u^2) :
    IsSquare ((r^2-s^2)^2-(t*u)^2) := by
  apply Rat.isSquare_intCast_iff.mp
  push_cast
  exact conic_square (a:=(a:ℚ)) (b:=(b:ℚ)) (r:=(r:ℚ)) (s:=(s:ℚ))
    (t:=(t:ℚ)) (u:=(u:ℚ)) (nz.imp (fun A => by exact_mod_cast A) (fun B => by exact_mod_cast B))
    (by exact_mod_cast N) (by exact_mod_cast H)

/-- The squared equations retain both possibilities for the relative sign.
The determinant below is independent of that choice. -/
theorem projection_products {P Q R S : G} {x y : ℤ}
    (h : ∀ j, |projections P Q R S j|=|directions x y j|) :
    let a := P.im*R.re
    let b := P.re*R.im
    let t := Q.im*S.re
    let u := Q.re*S.im
    (t^2=(a+b)^2 ∧ u^2=(a-b)^2) ∨ (t^2=(a-b)^2 ∧ u^2=(a+b)^2) := by
  dsimp only
  let a := P.im*R.re
  let b := P.re*R.im
  let t := Q.im*S.re
  let u := Q.re*S.im
  have E (j) := congrArg (fun z : ℤ => z^2) (h j)
  simp only [sq_abs] at E
  have H0 : (a+b)^2=x^2 := by
    simpa [projections,directions,Zsqrtd.im_mul,a,b,add_comm] using E 0
  have H1 : (a-b)^2=y^2 := by
    simpa [projections,directions,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,a,b,sub_eq_add_neg,
      add_comm,mul_comm] using E 1
  have H2 : (t+u)^2=(x+y)^2 := by
    simpa [projections,directions,Zsqrtd.im_mul,t,u,add_comm] using E 2
  have H3 : (t-u)^2=(x-y)^2 := by
    simpa [projections,directions,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,t,u,sub_eq_add_neg,
      add_comm,mul_comm] using E 3
  have M : t^2+u^2=2*(a^2+b^2) := by nlinarith only [H0,H1,H2,H3]
  have D : (t^2-u^2)^2=(4*a*b)^2 := by
    calc
      _ = (t+u)^2*(t-u)^2 := by ring
      _ = (x+y)^2*(x-y)^2 := by rw [H2,H3]
      _ = (x^2-y^2)^2 := by ring
      _ = _ := by rw [←H0,←H1]; ring
  have F : (t^2-u^2-4*a*b)*(t^2-u^2+4*a*b)=0 := by linear_combination D
  rcases mul_eq_zero.mp F with F|F
  · exact Or.inl ⟨by nlinarith only [M,F],by nlinarith only [M,F]⟩
  · exact Or.inr ⟨by nlinarith only [M,F],by nlinarith only [M,F]⟩

private theorem square_of_products {P Q R S : G} (neg : Bool)
    (pn : P≠0) (rn : R≠0) (N : normZ P=normZ Q) (M : normZ R=normZ S)
    (Ht : (Q.im*S.re)^2=(P.im*R.re+(if neg then -P.re else P.re)*R.im)^2)
    (Hu : (Q.re*S.im)^2=(P.im*R.re-(if neg then -P.re else P.re)*R.im)^2) :
    IsSquare (discriminant P Q) ∧ IsSquare (discriminant R S) := by
  let b := if neg then -P.re else P.re
  have B : b^2=P.re^2 := by cases neg <;> simp [b]
  have pn' : P.im≠0 ∨ b≠0 := by
    by_contra! h
    apply pn
    apply Zsqrtd.ext
    · have E : P.re^2=0 := by rw [←B,h.2,zero_pow (by decide : 2≠0)]
      by_contra nz
      exact (pow_ne_zero 2 nz) E
    · exact h.1
  have rn' : R.re≠0 ∨ R.im≠0 := by
    by_contra! h
    exact rn (by ext <;> simp [h.1,h.2])
  have NP : P.im^2+b^2=Q.im^2+Q.re^2 := by
    rw [B]
    unfold normZ at N
    linarith
  have NR : R.re^2+R.im^2=S.re^2+S.im^2 := M
  change (Q.im*S.re)^2=(P.im*R.re+b*R.im)^2 at Ht
  change (Q.re*S.im)^2=(P.im*R.re-b*R.im)^2 at Hu
  have Rform : (P.im*R.re+b*R.im)^2*S.im^2+(P.im*R.re-b*R.im)^2*S.re^2=
      (P.im^2+b^2)*S.re^2*S.im^2 := by rw [←Ht,←Hu,NP]; ring
  have Pform : (R.re*P.im+R.im*b)^2*Q.re^2+(R.re*P.im-R.im*b)^2*Q.im^2=
      (R.re^2+R.im^2)*Q.im^2*Q.re^2 := by
    rw [mul_comm R.re,mul_comm R.im,←Ht,←Hu,NR]
    ring
  refine ⟨?_,conic_square_int pn' NR Rform⟩
  have L := conic_square_int rn' NP Pform
  unfold discriminant
  convert L using 1
  rw [B]
  ring

/-- Both complementary prime pairs have square discriminants. The result
uses both edges and imposes no sign or height restriction. -/
theorem square_discriminants {P Q R S : G} {x y : ℤ}
    (pn : P≠0) (rn : R≠0) (N : normZ P=normZ Q) (M : normZ R=normZ S)
    (h : ∀ j, |projections P Q R S j|=|directions x y j|) :
    IsSquare (discriminant P Q) ∧ IsSquare (discriminant R S) := by
  rcases projection_products h with ⟨L,R⟩|⟨L,R⟩
  · exact square_of_products false pn rn N M L R
  · apply square_of_products true pn rn N M
    · simpa only [if_true,neg_mul,←sub_eq_add_neg] using L
    · simpa only [if_true,neg_mul,sub_neg_eq_add] using R

#print axioms projection_products
#print axioms square_discriminants

end
end ThreePrimeResidual.Physical.Binary.FourPrime.AllUnit.Hadamard

