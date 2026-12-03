import MagicSquareResearch.ThreePrimeStageSevenLocal
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! Skew comparisons for the three stage-seven layouts still in the ledger. -/
namespace ThreePrimeResidual.StageSeven

open Audit Physical StageTwo

def stageSeven : List (ℕ × String) :=
  [(2398, Row.efc.name), (2439, Row.eff.name), (2484, Row.efe.name)]

def stageSevenKeys : List ℕ := stageSeven.map Prod.fst

theorem stage_seven_count : stageSevenKeys.length = 3 ∧ stageSevenKeys.Nodup ∧
    stageSeven.all catalogue.contains = true := by decide +kernel

/-- Each selected signed layout contradicts the skew bound. -/
theorem stage_seven_no_layout {key : ℕ} {name : String} (row : (key,name) ∈ stageSeven)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [stageSeven, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded_2398 D L
  · exact excluded_2439 D L
  · exact excluded_2484 D L

theorem stage_seven_excludes_key {key : ℕ} {name : String} (listed : (key,name) ∈ catalogue)
    (selected : key ∈ stageSevenKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (p4 : p%4 = 1) (q4 : q%4 = 1) (r4 : r%4 = 1)
    (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp stage_seven_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact stage_seven_no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

theorem certified_square_avoids {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (p4 : p%4 = 1) (q4 : q%4 = 1) (r4 : r%4 = 1) :
    rawKey S.I.m (code S.I.M.Q) (code S.I.M.R) ∉ stageSevenKeys := by
  intro selected
  rcases S.lowerNorms with ⟨nb,nc⟩ | ⟨nb,nc⟩
  · exact stage_seven_excludes_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_seven_excludes_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms stage_seven_count
#print axioms stage_seven_excludes_key
#print axioms certified_square_avoids

end ThreePrimeResidual.StageSeven
