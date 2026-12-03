import MagicSquareResearch.ThreePrimeStageFiveRows
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! Physical exclusion of the stage-five rows in the audited remaining set. -/
namespace ThreePrimeResidual.StageFive

open Audit Physical StageTwo

def stageFive : List (ℕ × String) := [
  (347,"I0:0000/0011/01*0"),
  (1742,"I2:0000/0101/000*"),
  (2070,"I2:0000/0110/*000"),
  (2151,"I2:0000/*001/011*"),
  (2480,"I2:0000/0101/010*")]

def stageFiveKeys : List ℕ := stageFive.map Prod.fst

theorem stage_five_count : stageFiveKeys.length = 5 ∧ stageFiveKeys.Nodup ∧
    stageFive.all catalogue.contains = true := by decide +kernel

/-- Direct contradiction for each of the five selected layout pairs. -/
theorem stage_five_no_layout {key : ℕ} {name : String} (row : (key,name) ∈ stageFive)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [stageFive,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact excluded_347 D L
  · exact excluded_1742 D L
  · exact excluded_2070 D L
  · exact excluded_2151 D L
  · exact excluded_2480 D L

/-- Entry point for the combined signed catalogue reduction. -/
theorem stage_five_excludes_key {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (selected : key∈stageFiveKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp stage_five_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact stage_five_no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

theorem certified_square_avoids {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) :
    rawKey S.I.m (code S.I.M.Q) (code S.I.M.R) ∉ stageFiveKeys := by
  intro selected
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact stage_five_excludes_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_five_excludes_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms stage_five_count
#print axioms stage_five_no_layout
#print axioms stage_five_excludes_key
#print axioms certified_square_avoids

end ThreePrimeResidual.StageFive

