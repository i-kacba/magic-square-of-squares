import MagicSquareResearch.ThreePrimeContentCensusCertificate

/-! The finite direct exclusions outside the existing first and second stages. -/
namespace ThreePrimeResidual.ContentCensus
open Audit StageTwo

def directRows : List Row := [
  ⟨61, "I0:0000/0110/00*0", List.replicate 4 (.content 1 ![false,true,false] ![false,true,true] 0 2 1) ++ List.replicate 2 (.content 2 ![false,false,false] ![true,false,true] 3 0 2) ++ [.corner 0 false]⟩,
  ⟨222, "I0:0000/0*11/00*1", List.replicate 2 (.content 1 ![true,false,false] ![true,false,false] 1 2 1) ++ List.replicate 2 (.content 2 ![true,true,false] ![false,false,false] 0 1 2) ++ [.corner 0 false]⟩,
  ⟨351, "I0:0000/0011/01*1", [.content 0 ![false,false,false] ![true,false,false] 4 0 1] ++ [.content 1 ![true,false,false] ![true,false,false] 1 2 1]⟩,
  ⟨474, "I0:0000/0*01/01*1", List.replicate 6 (.content 0 ![false,false,false] ![true,false,false] 4 0 1) ++ List.replicate 2 (.content 2 ![true,false,false] ![true,false,false] 1 1 2) ++ [.corner 1 true]⟩,
  ⟨475, "I0:0000/0101/0*10", List.replicate 8 (.content 0 ![false,true,false] ![false,false,true] 0 2 1) ++ List.replicate 3 (.corner 0 false) ++ [.corner 2 true]⟩,
  ⟨476, "I0:0000/0*10/01*1", List.replicate 4 (.content 0 ![false,false,false] ![true,false,false] 4 0 1) ++ List.replicate 2 (.content 2 ![true,false,false] ![true,false,false] 1 0 2) ++ [.corner 1 true]⟩,
  ⟨477, "I0:0000/0111/0*01", List.replicate 2 (.content 0 ![false,false,false] ![true,false,false] 4 2 0) ++ [.corner 2 true]⟩,
  ⟨717, "I0:0000/0101/0*11", [.content 0 ![false,false,false] ![true,false,false] 4 0 1] ++ [.content 2 ![true,false,false] ![true,false,false] 1 2 1]⟩,
  ⟨802, "I0:0000/01*0/011*", List.replicate 2 (.content 2 ![false,true,false] ![false,true,true] 0 2 1) ++ List.replicate 2 (.content 3 ![true,false,false] ![true,false,false] 1 1 2) ++ [.corner 0 false]⟩,
  ⟨845, "I0:0000/0110/01*1", [.content 0 ![false,false,false] ![true,false,false] 4 0 1] ++ [.content 3 ![true,false,false] ![true,false,false] 1 2 1]⟩,
  ⟨849, "I0:0000/0101/*001", List.replicate 8 (.content 1 ![true,true,false] ![false,false,false] 0 2 1) ++ List.replicate 3 (.corner 0 false) ++ [.corner 2 false]⟩,
  ⟨972, "I0:0000/*001/01*1", List.replicate 4 (.content 0 ![false,false,false] ![true,false,false] 4 0 1) ++ List.replicate 2 (.content 2 ![true,false,false] ![true,false,false] 1 0 2) ++ [.corner 1 false]⟩,
  ⟨978, "I0:0000/*011/01*1", List.replicate 4 (.content 0 ![false,false,false] ![true,false,false] 4 0 1) ++ List.replicate 2 (.content 2 ![true,false,false] ![true,false,false] 1 0 2) ++ [.corner 1 false]⟩,
  ⟨1778, "I2:0000/0001/*010", [.content 0 ![false,false,false] ![true,false,false] 3 0 0] ++ List.replicate 3 (.content 3 ![false,false,false] ![true,true,false] 3 2 0) ++ [.corner 2 false]⟩,
  ⟨1780, "I2:0000/0001/*011", List.replicate 2 (.content 0 ![true,false,false] ![false,false,false] 0 0 2) ++ List.replicate 8 (.content 3 ![false,false,false] ![true,true,false] 3 2 0) ++ [.corner 2 false]⟩,
  ⟨1938, "I2:0000/0010/*001", List.replicate 2 (.content 2 ![false,false,false] ![true,true,false] 4 2 0) ++ [.corner 2 false]⟩,
  ⟨1944, "I2:0000/0010/*011", List.replicate 2 (.content 2 ![false,false,false] ![true,true,false] 4 2 0) ++ [.corner 2 false]⟩,
  ⟨1985, "I2:0000/*011/001*", List.replicate 6 (.content 2 ![false,false,false] ![true,false,true] 4 0 1) ++ List.replicate 2 (.content 3 ![true,true,false] ![false,false,false] 1 1 2) ++ [.corner 1 false]⟩,
  ⟨1988, "I2:0000/0101/001*", [.content 0 ![false,true,false] ![true,false,true] 1 2 1] ++ [.content 2 ![false,false,false] ![true,false,true] 4 0 1]⟩,
  ⟨2024, "I2:0000/0011/*010", [.content 2 ![false,false,false] ![true,false,true] 4 0 1] ++ [.content 3 ![true,true,false] ![false,false,false] 1 2 1]⟩,
  ⟨2316, "I2:0000/0110/*010", [.content 1 ![false,true,false] ![true,true,true] 1 2 1] ++ [.content 2 ![false,false,false] ![true,false,true] 4 0 1]⟩,
]

def directKeys : List ℕ := directRows.map Row.key

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem direct_rows_checked : directRows.all Row.checked = true := by decide +kernel

#print axioms direct_rows_checked

theorem direct_count : directKeys.length = 21 ∧ directKeys.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covers : directRows.all (fun t => decide ((t.key,t.name) ∈ catalogue)) = true := by
  decide +kernel

/-- All 21 selected keys are ruled out directly by the physical named layout. -/
theorem excluded_of_key {k : ℕ} {name : String} (listed : (k,name) ∈ catalogue)
    (key : k ∈ directKeys) {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ NamedLayout name a b c := by
  obtain ⟨sel,mem,eq⟩ := List.mem_map.mp key
  have catalogueRow := of_decide_eq_true (List.all_eq_true.mp covers sel mem)
  have same := List.inj_on_of_nodup_map catalogue_distinct.2 catalogueRow listed eq
  have ok := List.all_eq_true.mp direct_rows_checked sel mem
  have sameName : sel.name = name := congrArg Prod.snd same
  simpa only [sameName] using sel.excluded ok hp hq hr pq pr qr po qo ro na nb nc

#print axioms excluded_of_key
end ThreePrimeResidual.ContentCensus
