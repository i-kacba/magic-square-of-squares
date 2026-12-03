import MagicSquareResearch.ThreePrimeResidualAuditCone
import MagicSquareResearch.ThreePrimeResidualAuditRaw
import MagicSquareResearch.ThreePrimeResidualAuditGrid

/-! A single reduction on the pinned, named catalogue. The optional physical
input is restricted to the 115 matrices without a direct layout proof here. -/
namespace ThreePrimeResidual.Audit

open MagicSquareCenter AuditCone

/-- Schwarz's published orientation has first row 0000, marker at 0 or 2,
and lower signs 0 = negative, 1 = positive, * = balanced. -/
def namedWeights (name : String) (i : Fin 3) (j : Fin 4) : ℤ :=
  let chars := name.toList
  if i=0 then
    let m : ℕ := if chars[1]? = some '0' then 0 else 2
    if j.val=m then -1 else -2
  else
    match chars[(if i=1 then 8 else 13)+j.val]? with
    | some '0' => -1
    | some '1' => 1
    | _ => 0

private def lower (name : String) (i : Fin 3) : Fin 81 :=
  let v : Fin 4 → ℕ := fun j => (namedWeights name i j + 1).toNat
  ⟨(27*v 0 + 9*v 1 + 3*v 2 + v 3)%81,by omega⟩

private def decodedCorrect (e : ℕ × String) : Bool :=
  let m : Fin 4 := if namedWeights e.2 0 0 = -1 then 0 else 2
  let x := lower e.2 1
  let y := lower e.2 2
  decide (RawAdmissible m x y ∧ rawKey m x y = e.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem named_catalogue : catalogue.all decodedCorrect = true := by decide +kernel

theorem outstanding_count : (ledger.filter fun t => t.key != 389 && t.key != 471).length = 115 := by
  decide +kernel

def namedWord (name : String) (a b c : G) (j : Fin 4) :=
  factor a 2 (namedWeights name 0 j) * factor b 1 (namedWeights name 1 j) *
  factor c 1 (namedWeights name 2 j)

private theorem cfc_weights (t : Bool) :
    namedWeights (if t then "I0:0000/0101/0*01" else "I0:0000/0101/0*00") = AuditAxes.weights t := by
  funext i j
  cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem eee_weights : namedWeights "I2:0000/01*0/011*" = AuditLast.weights := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem names : catalogue.all (fun e => decide (
    (e.1=389 → e.2="I0:0000/0101/0*00") ∧
    (e.1=471 → e.2="I0:0000/0101/0*01") ∧
    (e.1=descentKey → e.2="I2:0000/01*0/011*"))) = true := by decide +kernel

/-- A signed physical layout in the pinned catalogue must lie among the
sixteen residual keys, provided its selected Schwarz bounds hold when its
key is one of the 115 outstanding cases. -/
theorem signed_catalogue_reduction {k : ℕ} {name : String} (listed : (k,name) ∈ catalogue)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    {a b c : G} (na : normZ a=(p:ℤ)) (nb : normZ b=(q:ℤ)) (nc : normZ c=(r:ℤ))
    (physical : let d := fun j => offset (namedWord name a b c j)
                Layout (d 0) (d 1) (d 2) (d 3))
    (bounds : ∀ t ∈ ledger, t.key=k → k≠389 → k≠471 →
      let x : Fin 3 → ℚ := ![(p:ℚ),(q:ℚ),(r:ℚ)]
      (∀ i, t.floors i ≤ x i) ∧ (∀ b∈t.terms, Meets x b)) :
    k ∈ AuditCone.residual := by
  have special := of_decide_eq_true (List.all_eq_true.mp names _ listed)
  have impossibleC (t : Bool) (h : name=(if t then "I0:0000/0101/0*01" else "I0:0000/0101/0*00")) : False := by
    have H := AuditAxes.cfc_no_layout hp hq hr pq pr qr (by omega) (by omega) na nb nc t
    apply H
    simpa only [h,namedWord,cfc_weights,AuditAxes.column] using physical
  by_cases k0 : k=389
  · exact (impossibleC false (special.1 k0)).elim
  by_cases k1 : k=471
  · exact (impossibleC true (special.2.1 k1)).elim
  have inCodes : k ∈ codes := List.mem_map.mpr ⟨_,listed,rfl⟩
  have cover : k ∈ ledger.map Certificate.key ++ descentKey :: AuditCone.residual := by
    simpa using (List.all_eq_true.mp partition.2.2.2.1 k inCodes)
  rcases List.mem_append.mp cover with h|h
  · obtain ⟨t,member,eqk⟩ := List.mem_map.mp h
    obtain ⟨floors,terms⟩ := bounds t member eqk k0 k1
    exact (excluded_given_bounds t member _ floors terms).elim
  · rcases List.mem_cons.mp h with e|r
    · exfalso
      apply AuditLast.no_layout hp hq hr pq pr qr po qo ro na nb nc
      have hn : name="I2:0000/01*0/011*" := special.2.2 e
      simpa only [hn,namedWord,eee_weights,AuditLast.column] using physical
    · exact r

#print axioms named_catalogue
#print axioms outstanding_count
#print axioms signed_catalogue_reduction
end ThreePrimeResidual.Audit
