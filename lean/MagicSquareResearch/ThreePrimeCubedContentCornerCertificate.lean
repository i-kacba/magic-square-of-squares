import MagicSquareResearch.ThreePrimeCubedContentCorner

/-! Interpretation of exceptional-corner certificates. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical AuditCone MagicSquareCenter
open Physical.Binary.ThreeBlock

inductive CornerTerm
  | content (c : Content)
  | corner (i : Fin 3) (right : Bool)

def CornerTerm.Valid (I : Indices) : CornerTerm → Prop
  | .content c => c.Valid I
  | .corner i right =>
      let j : Fin 4 := if right then 1 else 0
      (0 < I j i ∧ I j i < 2*exponents i) ∧
        ∀ k : Fin 4, k≠j → I k i=0 ∨ I k i=2*exponents i

instance (I : Indices) (term : CornerTerm) : Decidable (term.Valid I) := by
  cases term <;> unfold CornerTerm.Valid <;> infer_instance

private def cornerExponent (i : Fin 3) : V 3 :=
  ![![20,-4,-4], ![-12,12,-4], ![-12,-4,12]] i

def CornerTerm.bound : CornerTerm → Bound
  | .content c => c.bound
  | .corner i _ => ⟨cornerExponent i, ![2,0,0,0,0,0]⟩

private theorem corner_ratio (p q r : ℚ) (P : p≠0) (Q : q≠0) (R : r≠0) (i : Fin 3) :
    mon ![p,q,r] (cornerExponent i) =
      if i=0 then p^20/(q^2*r^2)^2
      else if i=1 then q^12/(p^6*r^2)^2 else r^12/(p^6*q^2)^2 := by
  fin_cases i <;> norm_num [mon,cornerExponent,Fin.prod_univ_succ,zpow_neg] <;> field_simp

theorem CornerTerm.meets (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (nz : HasNonzero D I) (term : CornerTerm) (ok : term.Valid I) :
    Meets (primeValues D) term.bound := by
  cases term with
  | content c => exact c.meets D range L nz ok
  | corner i right =>
    have H := corner_bound D range L nz i right ok.1 ok.2
    have P : 0 < (D.p:ℚ) := by exact_mod_cast D.hp.pos
    have Q : 0 < (D.q:ℚ) := by exact_mod_cast D.hq.pos
    have R : 0 < (D.r:ℚ) := by exact_mod_cast D.hr.pos
    change mon ![(D.p:ℚ),(D.q:ℚ),(D.r:ℚ)] (cornerExponent i) < mon consts ![2,0,0,0,0,0]
    rw [show mon consts ![2,0,0,0,0,0] = 4 by norm_num [mon,consts,Fin.prod_univ_succ],
      corner_ratio _ _ _ P.ne' Q.ne' R.ne']
    fin_cases i
    · change (D.p:ℤ)^20 < 4*((D.q:ℤ)^2*D.r^2)^2 at H
      change (D.p:ℚ)^20 / ((D.q:ℚ)^2*D.r^2)^2 < 4
      exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast H)
    · change (D.q:ℤ)^12 < 4*((D.p:ℤ)^6*D.r^2)^2 at H
      change (D.q:ℚ)^12 / ((D.p:ℚ)^6*D.r^2)^2 < 4
      exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast H)
    · change (D.r:ℤ)^12 < 4*((D.p:ℤ)^6*D.q^2)^2 at H
      change (D.r:ℚ)^12 / ((D.p:ℚ)^6*D.q^2)^2 < 4
      exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast H)

structure CornerRow where
  p : ℕ
  q : ℕ
  r : ℕ
  terms : List CornerTerm

abbrev CornerRow.indices (row : CornerRow) : Indices := profile row.p row.q row.r

def CornerRow.certificate (row : CornerRow) : Certificate :=
  ⟨0, ![5,5,5], row.terms.map CornerTerm.bound⟩

def CornerRow.checked (row : CornerRow) : Bool :=
  decide (InRange row.indices) &&
    row.terms.all (fun c => decide (c.Valid row.indices)) &&
    checks row.certificate

theorem CornerRow.excluded (row : CornerRow) (checked : row.checked = true)
    (D : PrimeWords) (L : HasLayout D row.indices) (nz : HasNonzero D row.indices) : False := by
  simp only [CornerRow.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨range,valid⟩,cert⟩ := checked
  have floors (i : Fin 3) : row.certificate.floors i ≤ primeValues D i := by
    fin_cases i
    · change (5:ℚ) ≤ (D.p:ℚ)
      exact_mod_cast D.floor_p
    · change (5:ℚ) ≤ (D.q:ℚ)
      exact_mod_cast D.floor_q
    · change (5:ℚ) ≤ (D.r:ℚ)
      exact_mod_cast D.floor_r
  apply sound row.certificate cert _ floors
  intro b mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  exact c.meets D range L nz (of_decide_eq_true (List.all_eq_true.mp valid c hc))

#print axioms CornerTerm.meets
#print axioms CornerRow.excluded
end ThreePrimeResidual.CubedContent
