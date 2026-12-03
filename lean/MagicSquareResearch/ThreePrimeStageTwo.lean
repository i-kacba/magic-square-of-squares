import MagicSquareResearch.ThreePrimeStageTwoCornerCases
import MagicSquareResearch.ThreePrimeStageTwoEdgeCases
import MagicSquareResearch.ThreePrimeStageTwoECECases
import MagicSquareResearch.ThreePrimePhysicalSquare

/-! The 27 signatures whose first exclusion is at Schwarz's second stage. -/
namespace ThreePrimeResidual.StageTwo
open Audit

def stageTwo : List (ℕ × String) := [
  (88,"I0:0000/0001/0010"),
  (97,"I0:0000/0001/0*10"),
  (99,"I0:0000/0001/0*11"),
  (100,"I0:0000/0001/0100"),
  (101,"I0:0000/0010/01*0"),
  (103,"I0:0000/0001/01*0"),
  (105,"I0:0000/0001/01*1"),
  (115,"I0:0000/0001/*010"),
  (117,"I0:0000/0001/*011"),
  (223,"I0:0000/0100/00*1"),
  (469,"I0:0000/0100/0*01"),
  (767,"I0:0000/0100/*001"),
  (1781,"I2:0000/0001/0100"),
  (1782,"I2:0000/0001/010*"),
  (1784,"I2:0000/0001/01*0"),
  (1904,"I2:0000/0100/00*1"),
  (1986,"I2:0000/0100/001*"),
  (2150,"I2:0000/0111/*001"),
  (2158,"I2:0000/0100/*001"),
  (2315,"I2:0000/*010/011*"),
  (2319,"I2:0000/*010/01*0"),
  (2321,"I2:0000/*010/010*"),
  (2322,"I2:0000/0100/*010"),
  (2396,"I2:0000/0111/*011"),
  (2442,"I2:0000/0100/01*1"),
  (2444,"I2:0000/0100/011*"),
  (2445,"I2:0000/0100/0111")]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem stage_two_count : stageTwo.length = 27 ∧ (stageTwo.map Prod.fst).Nodup ∧
    stageTwo.all (fun e => catalogue.contains e) = true := by decide +kernel
private theorem excluded_name (D : PrimeWords) {name : String}
    (row : name ∈ stageTwo.map Prod.snd) (L : D.LayoutAt name) : False := by
  simp only [stageTwo,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_88 D L
  · exact excluded_97 D L
  · exact excluded_99 D L
  · exact excluded_100 D L
  · exact excluded_101 D L
  · exact excluded_103 D L
  · exact excluded_105 D L
  · exact excluded_115 D L
  · exact excluded_117 D L
  · exact excluded_223 D L
  · exact excluded_469 D L
  · exact excluded_767 D L
  · exact excluded_1781 D L
  · exact excluded_1782 D L
  · exact excluded_1784 D L
  · exact excluded_1904 D L
  · exact excluded_1986 D L
  · exact excluded_2150 D L
  · exact excluded_2158 D L
  · exact excluded_2315 D L
  · exact excluded_2319 D L
  · exact excluded_2321 D L
  · exact excluded_2322 D L
  · exact excluded_2396 D L
  · exact excluded_2442 D L
  · exact excluded_2444 D L
  · exact excluded_2445 D L

/-- Actual Gaussian layout exclusion for the second-stage ledger entries. -/
theorem stage_two_no_layout {key : ℕ} {name : String} (row : (key,name)∈stageTwo)
    {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  exact excluded_name ⟨p,q,r,a,b,c,hp,hq,hr,pq,pr,qr,p4,q4,r4,na,nb,nc⟩
    (List.mem_map.mpr ⟨_,row,rfl⟩) layout

private def accepts_name (e : ℕ × String) : Bool :=
  if (stageTwo.map Prod.fst).contains e.1 then stageTwo.contains e else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem key_names : catalogue.all accepts_name = true := by decide +kernel

/-- A key alone suffices when the named physical layout comes from the catalogue. -/
theorem stage_two_excludes_key {key : ℕ} {name : String} (listed : (key,name)∈catalogue)
    (row : key∈stageTwo.map Prod.fst) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) : False := by
  have h := List.all_eq_true.mp key_names (key,name) listed
  have found : (stageTwo.map Prod.fst).contains key = true := List.contains_iff_mem.mpr row
  have matched : stageTwo.contains (key,name) = true := by simpa only [accepts_name,found,if_true] using h
  exact stage_two_no_layout (List.contains_iff_mem.mp matched) hp hq hr pq pr qr p4 q4 r4 na nb nc layout


/-- The selected key of a certified physical square avoids stage two in
either ordering of the two lower prime norms. -/
theorem certified_square_avoids {p q r : ℕ} {x y : ℤ}
    (S : Physical.CertifiedSquare p q r x y)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (p4 : p%4=1) (q4 : q%4=1) (r4 : r%4=1) :
    rawKey S.I.m (Physical.code S.I.M.Q) (Physical.code S.I.M.R) ∉ stageTwo.map Prod.fst := by
  intro key
  rcases S.lowerNorms with ⟨nb,nc⟩|⟨nb,nc⟩
  · exact stage_two_excludes_key S.listed key hp hq hr pq pr qr p4 q4 r4 S.ha nb nc S.signed
  · exact stage_two_excludes_key S.listed key hp hr hq pr pq qr.symm p4 r4 q4 S.ha nb nc S.signed

#print axioms certified_square_avoids
#print axioms aligned_lower_quotient
#print axioms aligned_first_quotient
#print axioms r_edge_quotient
#print axioms balanced_divisor_height
#print axioms stage_two_count
#print axioms stage_two_no_layout
#print axioms stage_two_excludes_key
end ThreePrimeResidual.StageTwo

