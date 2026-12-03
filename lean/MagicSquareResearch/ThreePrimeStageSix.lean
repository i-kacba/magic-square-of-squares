import MagicSquareResearch.ThreePrimeStageSixRows
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! Physical exclusion of the final three signed rows in the audited remaining set. -/
namespace ThreePrimeResidual.StageSix

open Audit Physical StageTwo

def stageSix : List (ℕ × String) := [
  (339,"I0:0000/0011/0*01"),
  (357,"I0:0000/0011/*001"),
  (855,"I0:0000/0101/*011")]

def stageSixKeys : List ℕ := stageSix.map Prod.fst

theorem stage_six_count : stageSixKeys.length = 3 ∧ stageSixKeys.Nodup ∧
    stageSix.all catalogue.contains = true := by decide +kernel

/-- Direct contradiction for each of the three selected layouts. -/
theorem stage_six_no_layout {key : ℕ} {name : String} (row : (key,name) ∈ stageSix)
    (D : PrimeWords) (L : D.LayoutAt name) : False := by
  simp only [stageSix,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact excluded_339 D L
  · exact excluded_357 D L
  · exact excluded_855 D L

/-- Entry point for the combined signed catalogue reduction. -/
theorem stage_six_excludes_key {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (selected : key∈stageSixKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp selected
  have row : sel ∈ catalogue := List.contains_iff_mem.mp
    (List.all_eq_true.mp stage_six_count.2.2 _ mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 row listed eq
  rw [same] at mem
  exact stage_six_no_layout mem ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩ layout

theorem certified_square_avoids {p q r : ℕ} {x y : ℤ} (S : CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) :
    rawKey S.I.m (code S.I.M.Q) (code S.I.M.R) ∉ stageSixKeys := by
  intro selected
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact stage_six_excludes_key S.listed selected hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_six_excludes_key S.listed selected hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms stage_six_count
#print axioms stage_six_no_layout
#print axioms stage_six_excludes_key
#print axioms certified_square_avoids

end ThreePrimeResidual.StageSix

