import MagicSquareResearch.ThreePrimeResidualAuditStageOneFullRowEdges
import MagicSquareResearch.ThreePrimeAlignedCorner

/-! The CFE and EFC rows whose stage-one certificates use the full middle row. -/
namespace ThreePrimeResidual.Physical

open Audit AuditStageOne

def cfeStageOne : List (ℕ × String) := [
  (49,"I0:0000/0011/00*0"), (89,"I0:0000/0010/00*1"),
  (213,"I0:0000/0011/00*1"), (761,"I0:0000/0100/01*1"),
  (799,"I0:0000/0110/01*0"), (803,"I0:0000/0101/01*0"),
  (805,"I0:0000/0111/01*0"), (845,"I0:0000/0110/01*1")]

def efcStageOne : List (ℕ × String) := [
  (1778,"I2:0000/0001/*010"), (1780,"I2:0000/0001/*011"),
  (1938,"I2:0000/0010/*001"), (1944,"I2:0000/0010/*011"),
  (2018,"I2:0000/0011/*000"), (2020,"I2:0000/0011/*001"),
  (2024,"I2:0000/0011/*010"), (2026,"I2:0000/0011/*011")]

def fullRowStageOne : List (ℕ × String) := cfeStageOne ++ efcStageOne

def fullRowStageOneKeys : List ℕ := fullRowStageOne.map Prod.fst

/-- Subset new relative to the direct proof of 2155 and the six aligned-lower keys. -/
def newFullRowStageOneKeys : List ℕ :=
  fullRowStageOneKeys.filter fun k => k != 2155 && !lowerAlignedKeys.contains k

theorem full_row_counts : fullRowStageOneKeys.length=16 ∧ newFullRowStageOneKeys.length=14 := by
  decide +kernel

theorem full_row_overlap :
    2155 ∉ fullRowStageOneKeys ∧ fullRowStageOneKeys.filter lowerAlignedKeys.contains = [213,799] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Each named exclusion is present in the pinned catalogue. -/
theorem full_row_catalogue : fullRowStageOne.all catalogue.contains = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem declared_names : catalogue.all (fun e =>
    decide (e.1∈fullRowStageOneKeys → e∈fullRowStageOne)) = true := by
  decide +kernel

private def flipCorner (name : String) : Bool := decide (namedWeights name 2 1=1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cfe_data {k : ℕ} {name : String} (h : (k,name)∈cfeStageOne) :
    FullMiddle name ∧ name.toList[1]?=some '0' ∧
    namedWeights name 0 0= -1 ∧ namedWeights name 0 1= -2 ∧
    namedWeights name 1 0= -1 ∧ namedWeights name 1 1=(if flipCorner name then 1 else -1) ∧
    namedWeights name 2 0= -1 ∧ namedWeights name 2 1=(if flipCorner name then 1 else -1) ∧
    namedWeights name 2 2=0 := by
  simp only [cfeStageOne,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem efc_data {k : ℕ} {name : String} (h : (k,name)∈efcStageOne) :
    FullMiddle name ∧
    namedWeights name 0 0= -2 ∧ namedWeights name 0 1= -2 ∧ namedWeights name 0 2= -1 ∧
    namedWeights name 1 0= -1 ∧ namedWeights name 1 1= -1 ∧
    namedWeights name 2 0=0 ∧ namedWeights name 2 1= -1 ∧
    (∀ j : Fin 4, j≠0 → namedWeights name 2 j= -1 ∨ namedWeights name 2 j=1) := by
  simp only [efcStageOne,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem excluded_full_row_stage_one {k : ℕ} {label : String} (listed : (k,label)∈catalogue)
    (key : k∈fullRowStageOneKeys) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord label a b c
      Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) : False := by
  have row := (of_decide_eq_true (List.all_eq_true.mp declared_names (k,label) listed)) key
  have nz := fun j => named_offset_ne_zero label j hp hq hr pq pr qr po na nb nc
  rcases List.mem_append.mp row with first | second
  · obtain ⟨full,marker,P0,P1,Q0,Q1,R0,R1,R2⟩ := cfe_data first
    have D := middle_opposite full hp hq hr pq pr qr po qo ro na nb nc layout
    have E := cfe_edge (flipCorner label) P0 P1 Q0 Q1 R0 R1 R2 hp hq hr pr qr po ro na nb nc layout
    have C : (p:ℤ)^16<4*((q:ℤ)^2*(r:ℤ)^2)^2 :=
      named_corner_height label 0 false hp hq hr pq pr qr po qo ro na nb nc
        (by norm_num [AuditStageOne.block,P0])
        (by intro j hj; change j≠0 at hj; simp [AuditStageOne.block,namedWeights,marker,hj])
        (nz 0) layout
    exact cfe_heights_incompatible hp hq hr po na D C E
  · obtain ⟨full,P0,P1,P2,Q0,Q1,R0,R1,rest⟩ := efc_data second
    have D := middle_opposite full hp hq hr pq pr qr po qo ro na nb nc layout
    have E := efc_edge P0 P1 P2 Q0 Q1 R0 R1 hp hq hr pq pr po ro na nb nc layout
    have C : (r:ℤ)^12 < 4*((p:ℤ)^4*(q:ℤ)^2)^2 :=
      named_corner_height label 2 false hp hq hr pq pr qr po qo ro na nb nc
        (by
          change -(1:ℤ)<namedWeights label 2 0 ∧ namedWeights label 2 0<1
          rw [R0]
          decide)
        (by intro j hj; exact rest j hj)
        (nz 0) layout
    exact efc_heights_incompatible hp hq hr D C E

#print axioms full_row_counts
#print axioms full_row_overlap
#print axioms full_row_catalogue
#print axioms excluded_full_row_stage_one
end ThreePrimeResidual.Physical
