import MagicSquareResearch.ThreePrimeStageTwoInputs
import MagicSquareResearch.ThreePrimeContentCensus
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! The two stage-four rows still present in the signed catalogue ledger. -/
namespace ThreePrimeResidual.StageFour

open Audit AuditStageOne Physical StageTwo

private def rowName (second : Bool) : String :=
  if second then "I0:0000/0110/00*1" else "I0:0000/0101/00*1"

private def omitted (second : Bool) : Fin 4 := if second then 0 else 1

private def flipLast (j : Fin 3) : Bool := decide (j = 2)

/-- The first two corner words have the same factors in both rows. -/
private theorem corner_words (second : Bool) (a b c : G) :
    namedWord (rowName second) a b c 0 = (star c)^2 * (star a)^3 * (a*(star b)^2) ∧
    namedWord (rowName second) a b c 1 = (star c)^2 * (star a)^3 * star (a*(star b)^2) := by
  have P₀ : namedWeights (rowName second) 0 0 = -1 := by cases second <;> decide +kernel
  have Q₀ : namedWeights (rowName second) 1 0 = -1 := by cases second <;> decide +kernel
  have R₀ : namedWeights (rowName second) 2 0 = -1 := by cases second <;> decide +kernel
  have P₁ : namedWeights (rowName second) 0 1 = -2 := by cases second <;> decide +kernel
  have Q₁ : namedWeights (rowName second) 1 1 = 1 := by cases second <;> decide +kernel
  have R₁ : namedWeights (rowName second) 2 1 = -1 := by cases second <;> decide +kernel
  constructor
  · rw [namedWord,P₀,Q₀,R₀]
    norm_num [factor,Int.toNat] <;> ring
  · rw [namedWord,P₁,Q₁,R₁]
    norm_num [factor,Int.toNat,star_mul,star_pow] <;> ring

/-- Schwarz's H1_(++-) at 225 and H0_(++-) at 229. -/
private theorem retained_content (second : Bool) (D : PrimeWords) (L : D.LayoutAt (rowName second)) :
    (D.q:ℤ)^2 < 2*(D.p:ℤ)^4 := by
  have H := ContentCensus.named_exponent_bound D.hp D.hq D.hr D.pq D.pr D.qr D.po D.qo D.ro
    D.na D.nb D.nc L (omitted second) flipLast false (!second) true 0 2 1 (Nat.zero_le _)
    (by cases second <;> decide +kernel) (by cases second <;> decide +kernel)
  have ko : K (omitted second)=2 := by cases second <;> decide
  rw [ko] at H
  have Q := D.floor_q
  have R := D.floor_r
  apply lt_of_mul_lt_mul_left (a:=(D.q:ℤ)^2*(D.r:ℤ)^2) _ (by positivity)
  linear_combination H

private theorem combine (D : PrimeWords)
    (C : (D.p:ℤ)^16 < 4*((D.q:ℤ)^2*(D.r:ℤ)^2)^2)
    (E : (D.r:ℤ)^4 < 2*(D.p:ℤ)*(D.q:ℤ)^2)
    (H : (D.q:ℤ)^2 < 2*(D.p:ℤ)^4) : False := by
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  change p^16 < 4*(q^2*r^2)^2 at C
  change r^4 < 2*p*q^2 at E
  change q^2 < 2*p^4 at H
  have P : 5 ≤ p := D.floor_p
  have Q : 5 ≤ q := D.floor_q
  have E' := mul_lt_mul_of_pos_left E (show 0<4*q^4 by positivity)
  have C' : p^16 < 8*p*q^6 := by nlinarith only [C,E']
  have H' := pow_lt_pow_left₀ H (sq_nonneg q) (by decide : (3:ℕ)≠0)
  have H'' := mul_lt_mul_of_pos_left H' (show 0<8*p by positivity)
  have B : p^3 < 64 := by
    apply lt_of_mul_lt_mul_left (a:=p^13) _ (by positivity)
    nlinarith only [C',H'']
  have low : (5:ℤ)^3 ≤ p^3 := pow_le_pow_left₀ (by decide) P 3
  omega

private theorem excluded_row (second : Bool) (D : PrimeWords) (L : D.LayoutAt (rowName second)) :
    False := by
  have C : (D.p:ℤ)^16 < 4*((D.q:ℤ)^2*(D.r:ℤ)^2)^2 :=
    D.corner L 0 false (by cases second <;> decide +kernel) (by cases second <;> decide +kernel)
  have E := D.edge L 0 3 0 0 1 2 true false (by decide) (by cases second <;> decide +kernel) (by
    obtain ⟨U,V⟩ := corner_words second D.a D.b D.c
    exact ⟨Or.inl (by simpa [side] using U),Or.inl (by simpa [side] using V)⟩)
  exact combine D C (by simpa using E) (retained_content second D L)

def stageFour : List (ℕ × String) := [
  (225,"I0:0000/0101/00*1"),
  (229,"I0:0000/0110/00*1")]

def stageFourKeys : List ℕ := stageFour.map Prod.fst

theorem stage_four_count : stageFourKeys.length = 2 ∧ stageFourKeys.Nodup ∧
    stageFour.all catalogue.contains = true := by decide +kernel

theorem stage_four_no_layout {key : ℕ} {name : String} (row : (key,name) ∈ stageFour)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [stageFour,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact excluded_row false D L
  · exact excluded_row true D L

/-- Entry point for the combined signed catalogue reduction. -/
theorem stage_four_excludes_key {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (selected : key∈stageFourKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp stage_four_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact stage_four_no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

theorem certified_square_avoids {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) :
    rawKey S.I.m (code S.I.M.Q) (code S.I.M.R) ∉ stageFourKeys := by
  intro selected
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact stage_four_excludes_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_four_excludes_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms stage_four_count
#print axioms stage_four_no_layout
#print axioms stage_four_excludes_key
#print axioms certified_square_avoids

end ThreePrimeResidual.StageFour
