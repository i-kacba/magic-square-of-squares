import MagicSquareResearch.ThreePrimeLowerPairHeight
import MagicSquareResearch.ThreePrimeResidualAuditStageOneNamedCorner

namespace ThreePrimeResidual.Physical

open Audit

/-- An intermediate first corner rules out every orientation in which the
two lower rows agree up to a single sign on a retained triple of full entries. -/
theorem first_corner_aligned_excluded {name : String} (marker : name.toList[1]?=some '0')
    {o : Fin 4} {opposite : Bool} (pairs : alignedLower name o opposite)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord name a b c
              Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) : False := by
  have nz := fun j => AuditStageOne.named_offset_ne_zero name j hp hq hr pq pr qr po na nb nc
  have upper := lower_pair_height hp hq hr qr po qo ro na nb nc pairs nz layout
  have small : ((q:ℤ)*r)^2 ≤ 3*(p:ℤ)^4 := by
    split at upper <;> nlinarith only [upper,show (0:ℤ)≤(p:ℤ)^4 by positivity]
  have corner := AuditStageOne.named_corner_height name 0 false hp hq hr pq pr qr po qo ro
    na nb nc (by norm_num [AuditStageOne.block,namedWeights,marker])
    (by intro j hj; change j ≠ 0 at hj; simp [AuditStageOne.block,namedWeights,marker,hj])
    (nz 0) layout
  norm_num [AuditStageOne.block,AuditStageOne.restNorm] at corner
  have squared := mul_self_le_mul_self (sq_nonneg ((q:ℤ)*r)) small
  have pmin : (2:ℤ)≤p := by exact_mod_cast hp.two_le
  have min8 : (36:ℤ) ≤ (p:ℤ)^8 :=
    le_trans (by decide : (36:ℤ)≤2^8) (pow_le_pow_left₀ (by decide) pmin 8)
  have last := mul_le_mul_of_nonneg_right min8 (show (0:ℤ)≤(p:ℤ)^8 by positivity)
  nlinarith only [corner,squared,last]

/-- The complete set of first-corner rows with an aligned full lower triple. -/
def lowerAlignedKeys : List ℕ := [90,102,213,471,758,799]

private def eligible (name : String) : Prop :=
  name.toList[1]?=some '0' ∧ ∃ (o : Fin 4) (opposite : Bool), alignedLower name o opposite

private instance (name : String) : Decidable (eligible name) :=
  inferInstanceAs (Decidable (_ ∧ ∃ (o : Fin 4) (opposite : Bool), alignedLower name o opposite))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem aligned_keys_complete : catalogue.all (fun e =>
    decide (e.1 ∈ lowerAlignedKeys ↔ eligible e.2)) = true := by decide +kernel

theorem excluded_lower_aligned {k : ℕ} {label : String} (listed : (k,label)∈catalogue)
    (key : k∈lowerAlignedKeys) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : let w := namedWord label a b c
              Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3))) : False := by
  have H := of_decide_eq_true (List.all_eq_true.mp aligned_keys_complete (k,label) listed)
  obtain ⟨marker,o,sign,pairs⟩ := H.mp key
  exact first_corner_aligned_excluded marker pairs hp hq hr pq pr qr po qo ro na nb nc layout

#print axioms aligned_keys_complete
#print axioms excluded_lower_aligned
#print axioms first_corner_aligned_excluded
end ThreePrimeResidual.Physical
