import MagicSquareResearch.ThreePrimeStageThreeBounds
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! The stage-three keys outside the already assigned direct exclusions. -/
namespace ThreePrimeResidual.StageThree

open Audit Physical StageTwo

private theorem combine_first (D : PrimeWords) (single : Bool)
    (C : (D.q:ℤ)^2*(D.r:ℤ)^2 < 2*(D.p:ℤ)^4)
    (E : (D.p:ℤ)^4 < 2*(if single then (D.r:ℤ)^2 else (D.q:ℤ)^2*(D.r:ℤ))) : False := by
  let p : ℤ := D.p
  let q : ℤ := D.q
  let r : ℤ := D.r
  have P := D.floor_p
  have Q : 5 ≤ q := D.floor_q
  have R : 5 ≤ r := D.floor_r
  change q^2*r^2 < 2*p^4 at C
  have H := mul_lt_mul_of_pos_left E (by decide : (0:ℤ)<2)
  cases single
  · have T : r<4 := by
      apply lt_of_mul_lt_mul_left (a:=q^2*r) _ (by positivity)
      change 2*p^4 < 2*(2*(q^2*r)) at H
      nlinarith only [C,H]
    omega
  · have T : q^2<4 := by
      apply lt_of_mul_lt_mul_left (a:=r^2) _ (by positivity)
      change 2*p^4 < 2*(2*r^2) at H
      nlinarith only [C,H]
    have Q2 : (5:ℤ)^2 ≤ q^2 := pow_le_pow_left₀ (by decide) Q 2
    omega

theorem excluded_231 (D : PrimeWords) (L : D.LayoutAt "I0:0000/0111/00*1") : False := by
  have C := first_middle_content D L 0 false (by decide) (by decide)
  have E := D.edge L 0 3 0 0 1 2 true false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0111/00*1" 0 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0111/00*1" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I0:0000/0111/00*1" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · left
      rw [namedWord,
        show namedWeights "I0:0000/0111/00*1" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I0:0000/0111/00*1" 1 1 = (1:ℤ) by decide,
        show namedWeights "I0:0000/0111/00*1" 2 1 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  have P := D.floor_p
  have Q := D.floor_q
  have R := D.floor_r
  norm_num [K] at C E
  have H := mul_lt_mul_of_pos_right C (show 0<(D.r:ℤ)^2 by positivity)
  have E' := mul_lt_mul_of_pos_left E (by decide : (0:ℤ)<2)
  have T : (D.p:ℤ)^3*(D.r:ℤ)^2 < 4 := by
    apply lt_of_mul_lt_mul_left (a:=(D.p:ℤ)*(D.q:ℤ)^2) _ (by positivity)
    nlinarith only [H,E']
  have M : (5:ℤ)^3*5^2 ≤ (D.p:ℤ)^3*(D.r:ℤ)^2 := by gcongr
  norm_num at M
  omega

theorem excluded_1783 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0001/0101") : False := by
  apply combine_first D true (lower_content D L (o:=1) (by decide) (opposite:=false) (by decide))
  exact first_edge D L true (by decide) (by
    change namedWord "I2:0000/0001/0101" D.a D.b D.c 0 = ((star D.a)^4 * (star D.b)^2) * ((star D.c)^2)
    rw [namedWord,
      show namedWeights "I2:0000/0001/0101" 0 0 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0001/0101" 1 0 = (-1:ℤ) by decide,
      show namedWeights "I2:0000/0001/0101" 2 0 = (-1:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring) (by
    change namedWord "I2:0000/0001/0101" D.a D.b D.c 1 = ((star D.a)^4 * (star D.b)^2) * star ((star D.c)^2)
    rw [namedWord,
      show namedWeights "I2:0000/0001/0101" 0 1 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0001/0101" 1 1 = (-1:ℤ) by decide,
      show namedWeights "I2:0000/0001/0101" 2 1 = (1:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)

theorem excluded_1946 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0010/010*") : False := by
  have C := first_middle_content D L 2 true (by decide) (by decide)
  have E := D.edge L 0 0 0 0 4 2 false false (by decide) (by decide) (by
    constructor
    · left
      rw [namedWord,
        show namedWeights "I2:0000/0010/010*" 0 0 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0010/010*" 1 0 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0010/010*" 2 0 = (-1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring
    · right
      rw [namedWord,
        show namedWeights "I2:0000/0010/010*" 0 1 = (-2:ℤ) by decide,
        show namedWeights "I2:0000/0010/010*" 1 1 = (-1:ℤ) by decide,
        show namedWeights "I2:0000/0010/010*" 2 1 = (1:ℤ) by decide]
      norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)
  have P := D.floor_p
  have Q := D.floor_q
  have R := D.floor_r
  norm_num [K] at C E
  have E' := mul_lt_mul_of_pos_left C (by decide : (0:ℤ)<2)
  have T : (D.r:ℤ)^2 < 6 := by
    apply lt_of_mul_lt_mul_left (a:=(D.r:ℤ)^2) _ (by positivity)
    have S : (D.r:ℤ)^4 < 6*(D.r:ℤ)^2 := by nlinarith only [E,E']
    nlinarith only [S]
  have M : (5:ℤ)^2 ≤ (D.r:ℤ)^2 := pow_le_pow_left₀ (by decide) R 2
  omega

theorem excluded_2027 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0011/0100") : False := by
  apply combine_first D true (lower_content D L (o:=0) (by decide) (opposite:=true) (by decide))
  exact first_edge D L true (by decide) (by
    change namedWord "I2:0000/0011/0100" D.a D.b D.c 0 = ((star D.a)^4 * (star D.b)^2) * ((star D.c)^2)
    rw [namedWord,
      show namedWeights "I2:0000/0011/0100" 0 0 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0011/0100" 1 0 = (-1:ℤ) by decide,
      show namedWeights "I2:0000/0011/0100" 2 0 = (-1:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring) (by
    change namedWord "I2:0000/0011/0100" D.a D.b D.c 1 = ((star D.a)^4 * (star D.b)^2) * star ((star D.c)^2)
    rw [namedWord,
      show namedWeights "I2:0000/0011/0100" 0 1 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0011/0100" 1 1 = (-1:ℤ) by decide,
      show namedWeights "I2:0000/0011/0100" 2 1 = (1:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)

theorem excluded_2152 (D : PrimeWords) (L : D.LayoutAt "I2:0000/0110/*001") : False := by
  apply combine_first D false (lower_content D L (o:=0) (by decide) (opposite:=true) (by decide))
  exact first_edge D L false (by decide) (by
    change namedWord "I2:0000/0110/*001" D.a D.b D.c 0 = ((star D.a)^4 * star D.c) * ((star D.b)^2 * D.c)
    rw [namedWord,
      show namedWeights "I2:0000/0110/*001" 0 0 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0110/*001" 1 0 = (-1:ℤ) by decide,
      show namedWeights "I2:0000/0110/*001" 2 0 = (0:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring) (by
    change namedWord "I2:0000/0110/*001" D.a D.b D.c 1 = ((star D.a)^4 * star D.c) * star ((star D.b)^2 * D.c)
    rw [namedWord,
      show namedWeights "I2:0000/0110/*001" 0 1 = (-2:ℤ) by decide,
      show namedWeights "I2:0000/0110/*001" 1 1 = (1:ℤ) by decide,
      show namedWeights "I2:0000/0110/*001" 2 1 = (-1:ℤ) by decide]
    norm_num [factor,side,Int.toNat,star_mul,star_pow] <;> ring)

def stageThree : List (ℕ × String) := [
  (231,"I0:0000/0111/00*1"),
  (1783,"I2:0000/0001/0101"),
  (1946,"I2:0000/0010/010*"),
  (2027,"I2:0000/0011/0100"),
  (2152,"I2:0000/0110/*001")]

def stageThreeKeys : List ℕ := stageThree.map Prod.fst

theorem stage_three_count : stageThreeKeys.length = 5 ∧ stageThreeKeys.Nodup ∧
    stageThree.all catalogue.contains = true := by decide +kernel

/-- Direct contradiction for each of the five selected layout pairs. -/
theorem stage_three_no_layout {key : ℕ} {name : String} (row : (key,name) ∈ stageThree)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [stageThree,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact excluded_231 D L
  · exact excluded_1783 D L
  · exact excluded_1946 D L
  · exact excluded_2027 D L
  · exact excluded_2152 D L

/-- Entry point for the combined signed catalogue reduction. -/
theorem stage_three_excludes_key {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (selected : key∈stageThreeKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp stage_three_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact stage_three_no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

theorem certified_square_avoids {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) :
    rawKey S.I.m (code S.I.M.Q) (code S.I.M.R) ∉ stageThreeKeys := by
  intro selected
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact stage_three_excludes_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_three_excludes_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms stage_three_count
#print axioms stage_three_no_layout
#print axioms stage_three_excludes_key
#print axioms certified_square_avoids

end ThreePrimeResidual.StageThree

