import MagicSquareResearch.GlobalQuartetBlocks
import Mathlib

/-! Full rank of the normalized conjugate-exponent matrix. The reduction
modulo three uses only the 81 coefficient vectors and 16 possible sign rows. -/

namespace GlobalQuartet

def signInt (b : Bool) : ℤ := if b then 1 else -1

def signedPhase {ι : Type*} [Fintype ι] (g : ι → ℂˣ) (s : ι → Bool) : ℂˣ :=
  ∏ i, g i ^ signInt (s i)

private def supp3 (c : Fin 4 → ZMod 3) : List (Fin 4) :=
  (List.finRange 4).filter fun j => c j ≠ 0

private def ix (c : Fin 4 → ZMod 3) : Fin 4 := (supp3 c)[0]?.getD 0
private def jx (c : Fin 4 → ZMod 3) : Fin 4 :=
  (supp3 c)[1]?.getD (if ix c=0 then 1 else 0)

private def pairSign (c : Fin 4 → ZMod 3) : Bool :=
  if (supp3 c).length=2 then c (ix c) ≠ c (jx c) else c (ix c) = c (jx c)

private def orth3 (c : Fin 4 → ZMod 3) (r : Fin 4 → Bool) : Prop :=
  ∑ j, c j * (signInt (r j) : ZMod 3) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cube_table : ∀ c : Fin 4 → ZMod 3,
    (∀ j, c j=0) ∨
    (ix c ≠ jx c ∧ ∀ r : Fin 4 → Bool, orth3 c r →
      signInt (r (ix c)) = signInt (pairSign c)*signInt (r (jx c))) ∨
    (∀ r : Fin 4 → Bool, orth3 c r →
      ∑ j, signInt (decide (c j=1))*signInt (r j)=0) := by
  unfold orth3
  decide +kernel

private theorem abs_im {z : ℂˣ} {a : ℚ} (h : Projects z a) :
    |(z:ℂ).im| = ((|a|:ℚ):ℝ) := by
  obtain ⟨x,_,h|h⟩ := h <;> simp only [h,Complex.neg_im,phase_im,abs_neg,Rat.cast_abs]

private theorem oriented_projects {z : ℂˣ} {a : ℚ} (h : Projects z a) (b : Bool) :
    Projects (z ^ signInt b) a := by
  cases b <;> simp only [signInt,Bool.false_eq_true,if_false,if_true,zpow_neg_one,zpow_one]
  exacts [inverse_projects h,h]

theorem mod_three_independence {ι : Type*} [Fintype ι] (g : ι → ℂˣ)
    (s : ι → Fin 4 → Bool) {a b : ℚ}
    (hnz : ∀ j : Fin 4, (![a,b,a+b,a-b] j) ≠ 0)
    (hd : Function.Injective (fun j : Fin 4 => |![a,b,a+b,a-b] j|))
    (hP : ∀ j, Projects (signedPhase g (fun i => s i j)) (![a,b,a+b,a-b] j)) :
    LinearIndependent (ZMod 3) (fun j i => (signInt (s i j) : ZMod 3)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have H (i : ι) : orth3 c (s i) := by
    simpa [orth3,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc i
  let z (j : Fin 4) := signedPhase g (fun i => s i j)
  rcases cube_table c with done | ⟨neq,h⟩ | h
  · exact done
  · exfalso
    have eq : z (ix c) = z (jx c) ^ signInt (pairSign c) := by
      unfold z signedPhase
      rw [← Finset.prod_zpow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_mul,h (s i) (H i),mul_comm]
    have p := oriented_projects (hP (jx c)) (pairSign c)
    change Projects (z (jx c) ^ _) _ at p
    rw [←eq] at p
    apply neq
    apply hd
    exact_mod_cast (abs_im (hP (ix c))).symm.trans (abs_im p)
  · exfalso
    let t (j : Fin 4) := decide (c j=1)
    have sum (i : ι) : ∑ j, signInt (s i j)*signInt (t j)=0 := by
      simpa only [t,mul_comm] using h (s i) (H i)
    have prod : ∏ j, z j ^ signInt (t j) = 1 := by
      simp only [z,signedPhase,← Finset.prod_zpow,← zpow_mul]
      rw [Finset.prod_comm]
      apply Finset.prod_eq_one
      intro i _
      have e := sum i
      rw [Fin.sum_univ_four] at e
      rw [Fin.prod_univ_four,← zpow_add,← zpow_add,← zpow_add,e,zpow_zero]
    have bad := (signed_character_excluded (a:=a) (b:=b) (z:=z) (hnz 0) (hnz 1)
      (sub_ne_zero.mp (show a-b≠0 from hnz 3)) (by intro eq; exact hnz 2 (by change a+b=0; rw [eq,neg_add_cancel]))
      hP t).1
    apply bad
    convert prod using 1
    apply Finset.prod_congr rfl
    intro j _
    cases Ht : t j <;> simp [signInt,Ht]

/-- An integral relation on the rational columns would have every
coefficient divisible by three. Dividing repeatedly excludes it. -/
theorem rational_of_mod_three {ι : Type*} (A : Fin 4 → ι → ℤ)
    (h : LinearIndependent (ZMod 3) (fun j i => (A j i : ZMod 3))) :
    LinearIndependent ℚ (fun j i => (A j i : ℚ)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  by_contra fail
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp fail
  let P (n : ℕ) := ∃ (d : Fin 4 → ℤ) (k : Fin 4), d k≠0 ∧ (d k).natAbs=n ∧
    ∀ i, ∑ l, d l*A l i=0
  have E : ∃ n, P n := by
    refine ⟨_,c,j,hj,rfl,fun i => ?_⟩
    have at_i := congrFun hc i
    have ev : (∑ l, (c l:ℚ)*(A l i:ℚ))=0 := by
      simpa [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,zsmul_eq_mul] using at_i
    exact_mod_cast ev
  obtain ⟨d,k,nz,hm,rel⟩ := Nat.find_spec E
  have modrel : ∑ j, (d j : ZMod 3) • (fun i => (A j i : ZMod 3)) = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) (rel i)
  have dvd3 (j : Fin 4) : (3:ℤ) ∣ d j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (d j) 3).mp ((Fintype.linearIndependent_iff.mp h) _ modrel j)
  let f (j : Fin 4) := d j / 3
  have recover (j : Fin 4) : 3*f j=d j := Int.mul_ediv_cancel' (dvd3 j)
  have fk := recover k
  have smaller : (f k).natAbs < Nat.find E := by omega
  apply (Nat.not_lt_of_ge (Nat.find_min' E (m:=(f k).natAbs) ?_)) smaller
  refine ⟨f,k,by intro eq; rw [eq] at fk; exact nz (by omega),rfl,?_⟩
  intro i
  have scaled : 3*(∑ l, f l*A l i)=0 := by
    rw [Finset.mul_sum]
    simpa only [← mul_assoc,recover] using (show ∑ l, 3*f l*A l i = 0 by simpa only [recover] using rel i)
  omega

theorem extreme_matrix_rank {ι : Type*} [Fintype ι] (g : ι → ℂˣ)
    (s : ι → Fin 4 → Bool) {a b : ℚ}
    (hnz : ∀ j : Fin 4, (![a,b,a+b,a-b] j) ≠ 0)
    (hd : Function.Injective (fun j : Fin 4 => |![a,b,a+b,a-b] j|))
    (hP : ∀ j, Projects (signedPhase g (fun i => s i j)) (![a,b,a+b,a-b] j)) :
    (Matrix.of fun (j : Fin 4) (i : ι) => (signInt (s i j) : ℚ)).rank = 4 ∧
    4 ≤ Fintype.card ι := by
  have h := mod_three_independence g s hnz hd hP
  have q := rational_of_mod_three (fun j i => signInt (s i j)) h
  have R := LinearIndependent.rank_matrix (M:=Matrix.of fun (j : Fin 4) (i : ι) =>
    (signInt (s i j) : ℚ)) q
  exact ⟨R,by simpa using h.fintype_card_le_finrank⟩

#print axioms mod_three_independence
#print axioms extreme_matrix_rank

end GlobalQuartet
