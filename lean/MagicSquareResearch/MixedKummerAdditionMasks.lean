import MagicSquareResearch.MixedKummerAdditionImages

/-! The three surviving generator bits turn Mumford multiplication into XOR. -/

namespace MagicSquareCenter.MixedKummerAddition

open Polynomial MixedQuarticOrder MixedKummerReal MixedDescentImage
open MixedDyadicDivisors (SquareClasses squareClass class_remove_square)

noncomputable section

private theorem class_congr {a b : K} (ha : a≠0) (hb : b≠0) (E : a=b) :
    squareClass a ha=squareClass b hb := by subst b; rfl

private def pick {R : Type*} [One R] (b : Bool) (x : R) : R :=
  if b then x else 1

private theorem pick_ne_zero (b : Bool) {x : K} (nx : x≠0) : pick b x≠0 := by
  cases b <;> simp [pick,nx]

private theorem class_pick (b : Bool) {x : K} (nx : x≠0) :
    squareClass (pick b x) (pick_ne_zero b nx)=pick b (squareClass x nx) := by
  cases b <;> simp [pick,class_one]

def namedClass (m : BitVec 4) : SquareClasses K :=
  pick (m.getLsbD 0) (squareClass (-1:K) (neg_ne_zero.mpr one_ne_zero)) *
  pick (m.getLsbD 1) (squareClass theta theta_ne_zero) *
  pick (m.getLsbD 2) (squareClass (eta:K) eta_ne_zero)

theorem rep_ne_zero {last : K} {m : BitVec 4} (endBit : m.getLsbD 3=false) :
    maskRepresentative last m≠0 := by
  simpa only [maskRepresentative,endBit,Bool.false_eq_true,if_false,mul_one,pick] using
    mul_ne_zero (mul_ne_zero (pick_ne_zero (m.getLsbD 0) (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0)))
      (pick_ne_zero (m.getLsbD 1) theta_ne_zero)) (pick_ne_zero (m.getLsbD 2) eta_ne_zero)

theorem class_representative {last : K} {m : BitVec 4} (endBit : m.getLsbD 3=false) :
    squareClass (maskRepresentative last m) (rep_ne_zero endBit)=namedClass m := by
  let a := pick (m.getLsbD 0) (-1:K)
  let b := pick (m.getLsbD 1) theta
  let c := pick (m.getLsbD 2) (eta:K)
  have an : a≠0 := pick_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have bn : b≠0 := pick_ne_zero _ theta_ne_zero
  have cn : c≠0 := pick_ne_zero _ eta_ne_zero
  have E : maskRepresentative last m=a*b*c := by
    simp only [maskRepresentative,endBit,Bool.false_eq_true,if_false,mul_one,pick,a,b,c]
  calc
    _ = squareClass (a*b*c) (mul_ne_zero (mul_ne_zero an bn) cn) :=
      class_congr _ _ E
    _ = _ := by
      rw [class_mul (mul_ne_zero an bn) cn,class_mul an bn]
      dsimp only [a,b,c,namedClass]
      rw [class_pick,class_pick,class_pick]

private theorem pick_xor {G : Type*} [Group G] (a b : Bool) (z : G) (z2 : z^2=1) :
    pick (a^^b) z=pick a z*pick b z := by
  cases a <;> cases b <;> simp [pick,←pow_two,z2]

private theorem interleave {G : Type*} [CommGroup G] (a b c d e f : G) :
    (a*d)*(b*e)*(c*f)=(a*b*c)*(d*e*f) := by
  rw [mul_mul_mul_comm a d b e,mul_mul_mul_comm (a*b) (d*e) c f]

theorem namedClass_xor (m n : BitVec 4) :
    namedClass (m^^^n)=namedClass m*namedClass n := by
  simp only [namedClass,BitVec.getLsbD_xor,pick_xor _ _ _ (class_sq _)]
  exact interleave (G:=SquareClasses K) _ _ _ _ _ _

theorem namedClass_sq (m : BitVec 4) : (namedClass m)^2=1 := by
  rw [pow_two,←namedClass_xor,BitVec.xor_self]
  simp only [namedClass,BitVec.getLsbD_zero,pick,Bool.false_eq_true,if_false]
  rw [one_mul (1:SquareClasses K), one_mul (1:SquareClasses K)]

theorem mask_zero_of_class_one {m : BitVec 4} (endBit : m.getLsbD 3=false)
    (H : namedClass m=1) : m=0 := by
  have E := (class_representative (last:=1) endBit).trans H
  obtain ⟨s,S⟩ := (class_eq_one_iff _).mp E
  let a : Fin 2 := if m.getLsbD 0 then 1 else 0
  let b : Fin 2 := if m.getLsbD 1 then 1 else 0
  let c : Fin 2 := if m.getLsbD 2 then 1 else 0
  have N : (-1:K)^a.val*theta^b.val*(eta:K)^c.val=s^2 := by
    have pick_pow (bit : Bool) (x : K) :
        x ^ (if bit then (1:Fin 2) else 0).val=pick bit x := by
      cases bit <;> simp [pick]
    dsimp only [a,b,c]
    rw [pick_pow,pick_pow,pick_pow]
    simpa only [maskRepresentative,endBit,Bool.false_eq_true,if_false,mul_one,pick] using S.symm
  obtain ⟨A,B,C⟩ := named_unit_mask_square_field N
  have A0 : m.getLsbD 0=false := by cases e : m.getLsbD 0 <;> simp_all [a]
  have B0 : m.getLsbD 1=false := by cases e : m.getLsbD 1 <;> simp_all [b]
  have C0 : m.getLsbD 2=false := by cases e : m.getLsbD 2 <;> simp_all [c]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i
  · exact A0
  · exact B0
  · exact C0
  · exact endBit

theorem namedClass_injective {m n : BitVec 4}
    (m0 : m.getLsbD 3=false) (n0 : n.getLsbD 3=false) (E : namedClass m=namedClass n) :
    m=n := by
  apply BitVec.xor_eq_zero_iff.mp
  apply mask_zero_of_class_one (by
    rw [BitVec.getLsbD_xor,m0,n0]
    rfl)
  rw [namedClass_xor,E,←pow_two,namedClass_sq]

/-- A representative of the usual signed evaluation supplies its named class. -/
theorem namedClass_of_mumford {u : ℚ[X]} (un : beta u≠0) {last : K} {m : BitVec 4}
    (endBit : m.getLsbD 3=false) {q : K} (qn : q≠0)
    (repr : maskRepresentative last m=beta u*q^2) :
    namedClass m=betaClass u un :=
  (class_representative endBit).symm.trans
    (class_remove_square un qn (rep_ne_zero endBit) repr)

theorem branch_namedClass :
    betaClass MixedCantorLog.branch.u branch_value_ne_zero=namedClass (3:BitVec 4) := by
  rw [branch_class]
  have A : (3:BitVec 4).getLsbD 0=true := by decide
  have B : (3:BitVec 4).getLsbD 1=true := by decide
  have C : (3:BitVec 4).getLsbD 2=false := by decide
  simp only [namedClass,A,B,C,pick,if_true,Bool.false_eq_true,if_false]
  rw [mul_one (_ : SquareClasses K),
    ←class_mul (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0)) theta_ne_zero]
  apply class_congr
  simp

theorem seed_namedClass :
    betaClass MixedCantorLog.seed.u seed_value_ne_zero=namedClass (4:BitVec 4) := by
  rw [seed_class]
  have A : (4:BitVec 4).getLsbD 0=false := by decide
  have B : (4:BitVec 4).getLsbD 1=false := by decide
  have C : (4:BitVec 4).getLsbD 2=true := by decide
  simp only [namedClass,A,B,C,pick,if_true,Bool.false_eq_true,if_false]
  rw [one_mul (1:SquareClasses K),one_mul (squareClass (eta:K) eta_ne_zero)]

/-- The arithmetic needed by `KummerData.add`. The inputs describe the
Mumford chart of each class and the actual Cantor operation on its polynomials. -/
theorem mask_add_of_cantor {J : Type*} [Add J] (mask : J → BitVec 4)
    (chart : J → MixedCantorLog.Chart) (valid : ∀ x, (chart x).u.Monic ∧ (chart x).u.natDegree≤2)
    (endBit : ∀ x, (mask x).getLsbD 3=false)
    (rep : ∀ x, namedClass (mask x)=betaClass (chart x).u
      (beta_ne_zero (valid x).1 ((valid x).2.trans_lt (by decide : 2<4))))
    (addition : ∀ x y, CantorOutput (chart x).u (chart x).v (chart y).u (chart y).v (chart (x+y)).u) :
    ∀ x y, mask (x+y)=mask x ^^^ mask y := by
  intro x y
  have N (z : J) : beta (chart z).u≠0 :=
    beta_ne_zero (valid z).1 ((valid z).2.trans_lt (by decide : 2<4))
  apply namedClass_injective (endBit _) (by
    rw [BitVec.getLsbD_xor,endBit x,endBit y]
    rfl)
  rw [namedClass_xor,rep (x+y),rep x,rep y]
  exact cantor_beta_mul (valid x).1 (valid y).1 (valid (x+y)).1 (N x) (N y) (N (x+y)) (addition x y)

theorem branch_mask_eq_three {m : BitVec 4} (endBit : m.getLsbD 3=false)
    (rep : namedClass m=betaClass MixedCantorLog.branch.u branch_value_ne_zero) :
    m=3 := namedClass_injective endBit (by decide) (rep.trans branch_namedClass)

theorem seed_mask_eq_four {m : BitVec 4} (endBit : m.getLsbD 3=false)
    (rep : namedClass m=betaClass MixedCantorLog.seed.u seed_value_ne_zero) :
    m=4 := namedClass_injective endBit (by decide) (rep.trans seed_namedClass)

theorem exact_global_images {mT mP : BitVec 4}
    (T0 : mT.getLsbD 3=false) (P0 : mP.getLsbD 3=false)
    (T : namedClass mT=betaClass MixedCantorLog.branch.u branch_value_ne_zero)
    (P : namedClass mP=betaClass MixedCantorLog.seed.u seed_value_ne_zero) :
    globalImage mT=0b00000010011 ∧ globalImage mP=0b00001010010 := by
  rw [branch_mask_eq_three T0 T,seed_mask_eq_four P0 P]
  exact ⟨dyadic_certificate.2.2.1,dyadic_certificate.2.2.2⟩

#print axioms namedClass_injective
#print axioms mask_add_of_cantor
#print axioms exact_global_images

end
end MagicSquareCenter.MixedKummerAddition
