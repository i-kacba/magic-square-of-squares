import MagicSquareResearch.ThreePrimeResidualAuditStageOneNamedCorner

/-! The seven stage-one CCC names have three strict corner bounds. -/
namespace ThreePrimeResidual.AuditStageOne

open Audit

def stageOneCCC : List (ℕ × String) := [
  (466,"I0:0000/0*01/0*10"),
  (468,"I0:0000/0*01/0*11"),
  (484,"I0:0000/*001/0*10"),
  (486,"I0:0000/*011/0*01"),
  (726,"I0:0000/*001/0*11"),
  (1222,"I0:0000/*001/*010"),
  (1224,"I0:0000/*001/*011")]

private def exceptionRight (name : String) (i : Fin 3) : Bool :=
  !decide (-(block i:ℤ)<namedWeights name i 0 ∧ namedWeights name i 0<block i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem ccc_incidence {k : ℕ} {name : String} (row : (k,name) ∈ stageOneCCC) (i : Fin 3) :
    let j : Fin 4 := (if exceptionRight name i then 1 else 0);
    (-(block i:ℤ)<namedWeights name i j ∧ namedWeights name i j<block i) ∧
    (∀ v : Fin 4, v≠j → namedWeights name i v= -(block i:ℤ) ∨ namedWeights name i v=block i) := by
  simp only [stageOneCCC,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases i <;> decide +kernel

theorem ccc_no_layout {k : ℕ} {name : String} (row : (k,name) ∈ stageOneCCC)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ)) :
    let w := fun j => namedWord name a b c j
    ¬ Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  dsimp only
  intro physical
  have H (i : Fin 3) := named_corner_height name i (exceptionRight name i)
    hp hq hr pq pr qr po qo ro na nb nc (ccc_incidence row i).1 (ccc_incidence row i).2
    (named_offset_ne_zero name _ hp hq hr pq pr qr po na nb nc) physical
  have b0 : (p:ℤ)^16 < 4*(q:ℤ)^4*(r:ℤ)^4 := by
    have B : (p:ℤ)^16 < 4*((q:ℤ)^2*(r:ℤ)^2)^2 := H 0
    exact B.trans_le (by ring_nf; exact le_rfl)
  have b1 : (q:ℤ)^12 < 4*(p:ℤ)^8*(r:ℤ)^4 := by
    have B : (q:ℤ)^12 < 4*((p:ℤ)^4*(r:ℤ)^2)^2 := H 1
    exact B.trans_le (by ring_nf; exact le_rfl)
  have b2 : (r:ℤ)^12 < 4*(p:ℤ)^8*(q:ℤ)^4 := by
    have B : (r:ℤ)^12 < 4*((p:ℤ)^4*(q:ℤ)^2)^2 := H 2
    exact B.trans_le (by ring_nf; exact le_rfl)
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qp : (0:ℤ)<q := by exact_mod_cast hq.pos
  have rp : (0:ℤ)<r := by exact_mod_cast hr.pos
  have B := mul_lt_mul'' (mul_lt_mul'' b0 b1 (by positivity) (by positivity)) b2
    (by positivity) (by positivity)
  have C : ((p:ℤ)^16*(q:ℤ)^8*(r:ℤ)^8)*((q:ℤ)^4*(r:ℤ)^4)
      < ((p:ℤ)^16*(q:ℤ)^8*(r:ℤ)^8)*64 := by
    calc
      _ = ((p:ℤ)^16*(q:ℤ)^12)*(r:ℤ)^12 := by ring
      _ < (4*(q:ℤ)^4*(r:ℤ)^4)*(4*(p:ℤ)^8*(r:ℤ)^4)*(4*(p:ℤ)^8*(q:ℤ)^4) := B
      _ = _ := by ring
  have small := lt_of_mul_lt_mul_left C (by positivity)
  have q2 : (2:ℤ)≤q := by exact_mod_cast hq.two_le
  have r2 : (2:ℤ)≤r := by exact_mod_cast hr.two_le
  have big : (2:ℤ)^4*(2:ℤ)^4≤(q:ℤ)^4*(r:ℤ)^4 := by gcongr
  norm_num at big
  omega

#print axioms ccc_no_layout
end ThreePrimeResidual.AuditStageOne
