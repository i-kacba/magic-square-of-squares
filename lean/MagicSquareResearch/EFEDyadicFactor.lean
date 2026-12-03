import MagicSquareResearch.EFEFullPrime
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Four signed EFE frames excluded by a dyadic cofactor and the component at p. -/
namespace ThreePrimeResidual.EFEDyadicFactor
open FullPrime EFEFullPrime

/-- Bihomogeneous monomials of bidegree (7,3). -/
private def mon {R : Type*} [CommRing R] (A U C V : R) (i j : ℕ) :=
  A^i * U^(7-i) * C^j * V^(3-j)

private def residual {R : Type*} [CommRing R] (first s : Bool) (A U C V : R) :=
  let m := mon A U C V
  (if first then 1 else 2) * (m 7 3 + m 0 0) +
  (if first then 2 else 1) * (m 6 2 + m 1 1 + m 5 1 + m 2 2 + m 4 0 + m 3 3) +
  signed (if first then s else !s) (m 7 1 + m 0 2 + m 4 2 + m 3 1)

def pat (first : Bool) : Pattern := if first then .A else .C
def plusSign (first s : Bool) := if first then !s else false
def minusSign (first s : Bool) := if first then s else true

private theorem factorization (first s : Bool) (a c : G) :
    let z := strippedColumn (pat first) a c
    let S := errorPlus z s (plusSign first s)
    let T := errorMinus z s (minusSign first s)
    star S*T-S*star T = -signed s ((a^2*c^2-(star a)^2*(star c)^2) *
      residual first s (a^2) ((star a)^2) (c^2) ((star c)^2)) := by
  cases first <;> cases s <;>
    norm_num [pat,plusSign,minusSign,errorPlus,errorMinus,strippedColumn,baseColumn,strip,
      pWeight,qPositive,rWeight,factor,signed,residual,mon,star_mul,star_pow,
      Matrix.cons_val_two,Matrix.cons_val_three] <;>
    simp only [show Int.toNat 2=2 from rfl, show Int.toNat 3=3 from rfl,
      show Int.toNat 4=4 from rfl] <;> ring

private theorem four_dvd_square_diff (a : G) : (4:G) ∣ a^2-(star a)^2 := by
  refine ⟨⟨0,a.re*a.im⟩,?_⟩
  ext <;> simp [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem diagonal {R : Type*} [CommRing R] (first s : Bool) (U V : R) :
    residual first s U U V V =
      (if first then (if s then 10 else 18) else (if s then 14 else 6))*U^7*V^3 := by
  cases first <;> cases s <;> norm_num [residual,mon,signed] <;> ring

private theorem map_residual {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (first s : Bool) (A U C V : R) :
    f (residual first s A U C V)=residual first s (f A) (f U) (f C) (f V) := by
  cases first <;> cases s <;> simp [residual,mon,signed,map_ofNat]

private theorem residual_ne (first s : Bool) {a c : G}
    (ao : Odd (normZ a)) (co : Odd (normZ c)) :
    residual first s (a^2) ((star a)^2) (c^2) ((star c)^2) ≠ 0 := by
  intro zero
  let I := Ideal.span ({(4:G)} : Set G)
  let f := Ideal.Quotient.mk I
  have eq (w : G) : f (w^2)=f ((star w)^2) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (four_dvd_square_diff w))
  have hz := congrArg f zero
  rw [map_residual,eq a,eq c,←map_residual,map_zero] at hz
  have divides : (4:G) ∣ residual first s ((star a)^2) ((star a)^2) ((star c)^2) ((star c)^2) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [diagonal] at divides
  obtain ⟨w,hw⟩ := divides
  have oddTotal : Odd (((normZ a)^2)^7 * ((normZ c)^2)^3) := ao.pow.pow.mul co.pow.pow
  obtain ⟨k,hk⟩ := oddTotal
  have hn := congrArg normZ hw
  cases first <;> cases s <;>
    simp only [Bool.false_eq_true, if_false, if_true,normZ_mul,normZ_pow,normZ_star] at hn <;>
    norm_num [show normZ (4:G)=16 by decide, show normZ (6:G)=36 by decide,
      show normZ (10:G)=100 by decide, show normZ (14:G)=196 by decide, show normZ (18:G)=324 by decide] at hn <;>
    rw [mul_assoc, hk] at hn <;> omega

private theorem separate {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (ne : p≠r)
    (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    a^2*c^2-(star a)^2*(star c)^2 ≠ 0 := by
  intro h
  obtain ⟨P⟩ := component hp po na
  let : Fact (1 < p^2) := ⟨by have := hp.two_le; nlinarith⟩
  have eqn := congrArg P.f (sub_eq_zero.mp h)
  simp only [map_mul,map_pow,P.kill,zero_mul] at eqn
  have hu := (P.other.pow 2).mul ((norm_units hp hr ne nc P.f).2.pow 2)
  exact hu.ne_zero eqn.symm

private theorem cross_zero {S T : G} (h : proj S T=0) : star S*T-S*star T=0 := by
  have h' : (star S*T).im=0 := h
  have self (w : G) (hw : w.im=0) : w=star w := by ext <;> simp [hw]
  have k := self _ h'
  rw [star_mul,star_star,mul_comm (star T)] at k
  exact sub_eq_zero.mpr k

/-- `first=true` tests A at (s,-s,s), and `first=false` tests C at (s,+,-).
The signs in parentheses are ordinary ±1 in the stripped frame. -/
theorem excluded {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (ne : p≠r)
    (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (first s : Bool) :
    let z := strippedColumn (pat first) a c
    proj (errorPlus z s (plusSign first s)) (errorMinus z s (minusSign first s)) ≠ 0 := by
  dsimp only
  intro h
  have zero := cross_zero h
  rw [factorization first s a c] at zero
  have nz := mul_ne_zero (separate hp hr ne po na nc) (residual_ne first s ao co)
  cases s <;> simp [signed,nz] at zero

/-- Every realization of one of these two matrices has a witness for the
exact full-prime test outside the two forbidden sign triples. -/
theorem surviving_frame {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pr : p≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) (first : Bool) :
    let d := fun j => offset (EFEFullPrime.column (pat first) a b c j)
    let z := strippedColumn (pat first) a c
    Layout (d 0) (d 1) (d 2) (d 3) ↔
      ∃ s t v : Bool, let S := errorPlus z s t; let T := errorMinus z s v
        ¬(t=plusSign first s ∧ v=minusSign first s) ∧
        proj S T=0 ∧ primitiveNorm S=q^4 ∧ primitiveNorm T=q^4 ∧ proj (b^4) S=0 := by
  dsimp only
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  have frame := exact_frame hq qo (pat first) nb ao co
  dsimp only at frame
  rw [frame]
  constructor
  · rintro ⟨s,t,v,h⟩
    refine ⟨s,t,v,?_,h⟩
    rintro ⟨rfl,rfl⟩
    exact excluded hp hr pr po na nc ao co first s h.1
  · rintro ⟨s,t,v,_,h⟩
    exact ⟨s,t,v,h⟩

#print axioms excluded
#print axioms surviving_frame
end ThreePrimeResidual.EFEDyadicFactor
