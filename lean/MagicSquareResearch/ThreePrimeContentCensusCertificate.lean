import MagicSquareResearch.ThreePrimeContentCensus

/-! Interpretation of the finite common-content certificates. -/
namespace ThreePrimeResidual.ContentCensus
open Audit AuditCone Physical StageTwo

inductive Constraint
  | content (deleted : Fin 4) (flip side : Fin 3 → Bool) (u v w : ℕ)
  | corner (row : Fin 3) (right : Bool)

def Constraint.Valid (name : String) : Constraint → Prop
  | .content o f s u v w =>
      u ≤ minimumExponent name 0 o f (s 0) ∧ v ≤ minimumExponent name 1 o f (s 1) ∧
        w ≤ minimumExponent name 2 o f (s 2)
  | .corner i exc =>
      (-(AuditStageOne.block i:ℤ) < namedWeights name i (if exc then 1 else 0) ∧
        namedWeights name i (if exc then 1 else 0) < AuditStageOne.block i) ∧
      ∀ j : Fin 4, j ≠ (if exc then 1 else 0) →
        namedWeights name i j = -(AuditStageOne.block i:ℤ) ∨ namedWeights name i j = AuditStageOne.block i

instance (name : String) (a : Constraint) : Decidable (a.Valid name) := by
  cases a <;> unfold Constraint.Valid <;> infer_instance

private def constant (o : Fin 4) : Fin 6 → ℤ :=
  if o.val < 2 then ![1,0,0,0,0,0] else ![0,1,0,0,0,0]

private def cornerExponent (i : Fin 3) : V 3 :=
  ![![16,-4,-4], ![-8,12,-4], ![-8,-4,12]] i

def Constraint.bound : Constraint → Bound
  | .content o _ _ u v w =>
      ⟨![((u*2:ℕ):ℤ)-4,((v*2:ℕ):ℤ)-2,((w*2:ℕ):ℤ)-2], constant o⟩
  | .corner i _ => ⟨cornerExponent i, ![2,0,0,0,0,0]⟩

private theorem const_content (o : Fin 4) :
    mon consts (constant o) = (K o : ℚ) := by
  fin_cases o <;> norm_num [mon,consts,constant,K,Fin.prod_univ_succ]

private theorem const_corner : mon consts ![2,0,0,0,0,0] = 4 := by
  norm_num [mon,consts,Fin.prod_univ_succ]

private theorem rat_ratio (p q r : ℚ) (P : p≠0) (Q : q≠0) (R : r≠0) (u v w : ℕ) :
    mon ![p,q,r] ![((u*2:ℕ):ℤ)-4,((v*2:ℕ):ℤ)-2,((w*2:ℕ):ℤ)-2] =
      (p^u*q^v*r^w)^2/(p^4*q^2*r^2) := by
  simp [mon,Fin.prod_univ_succ,zpow_sub₀ P,zpow_sub₀ Q,zpow_sub₀ R,
    div_mul_div_comm,mul_pow,zpow_mul,mul_assoc]

private theorem corner_ratio (p q r : ℚ) (P : p≠0) (Q : q≠0) (R : r≠0) (i : Fin 3) :
    mon ![p,q,r] (cornerExponent i) =
      if i=0 then p^16/(q^2*r^2)^2
      else if i=1 then q^12/(p^4*r^2)^2 else r^12/(p^4*q^2)^2 := by
  fin_cases i <;> norm_num [mon,cornerExponent,Fin.prod_univ_succ,zpow_neg] <;>
    field_simp

/-- Each checked term comes from an actual oriented common divisor or an
exceptional corner, with no numerical hypotheses about prime ratios. -/
theorem Constraint.meets {name : String} (z : Constraint) (valid : z.Valid name)
    {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%2=1) (qo : q%2=1) (ro : r%2=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (layout : NamedLayout name a b c) :
    Meets ![(p:ℚ),(q:ℚ),(r:ℚ)] z.bound := by
  have P : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have Q : 0 < (q:ℚ) := by exact_mod_cast hq.pos
  have R : 0 < (r:ℚ) := by exact_mod_cast hr.pos
  cases z with
  | content o f s u v w =>
    have H := named_exponent_bound hp hq hr pq pr qr po qo ro na nb nc layout
      o f (s 0) (s 1) (s 2) u v w valid.1 valid.2.1 valid.2.2
    have H' : ((p:ℚ)^u*q^v*r^w)^2 < (K o:ℚ)*((p:ℚ)^4*q^2*r^2) := by exact_mod_cast H
    change mon ![(p:ℚ),(q:ℚ),(r:ℚ)]
      ![((u*2:ℕ):ℤ)-4,((v*2:ℕ):ℤ)-2,((w*2:ℕ):ℤ)-2] < mon consts (constant o)
    rw [rat_ratio _ _ _ P.ne' Q.ne' R.ne',const_content]
    exact (div_lt_iff₀ (by positivity)).mpr H'
  | corner i exc =>
    have H := AuditStageOne.named_corner_height name i exc hp hq hr pq pr qr po qo ro na nb nc
      valid.1 valid.2 (AuditStageOne.named_offset_ne_zero name _ hp hq hr pq pr qr po na nb nc) layout
    change mon ![(p:ℚ),(q:ℚ),(r:ℚ)] (cornerExponent i) < mon consts ![2,0,0,0,0,0]
    rw [const_corner,corner_ratio _ _ _ P.ne' Q.ne' R.ne']
    fin_cases i
    · norm_num [AuditStageOne.block,AuditStageOne.restNorm] at H ⊢
      apply (div_lt_iff₀ (by positivity)).mpr
      exact_mod_cast H
    · norm_num [AuditStageOne.block,AuditStageOne.restNorm] at H ⊢
      apply (div_lt_iff₀ (by positivity)).mpr
      exact_mod_cast H
    · norm_num [AuditStageOne.block,AuditStageOne.restNorm] at H ⊢
      apply (div_lt_iff₀ (by positivity)).mpr
      exact_mod_cast H

structure Row where
  key : ℕ
  name : String
  terms : List Constraint

def Row.certificate (r : Row) : Certificate :=
  ⟨r.key, ![5,5,5], r.terms.map Constraint.bound⟩

def Row.checked (r : Row) : Bool :=
  r.terms.all (fun a => decide (a.Valid r.name)) && checks r.certificate

theorem Row.excluded (row : Row) (checked : row.checked = true)
    {p q r : ℕ} {a b c : G}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (po : p%4=1) (qo : q%4=1) (ro : r%4=1)
    (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r) :
    ¬ NamedLayout row.name a b c := by
  intro layout
  simp only [Row.checked,Bool.and_eq_true] at checked
  obtain ⟨valid,cert⟩ := checked
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  have q5 : 5 ≤ q := by have := hq.two_le; omega
  have r5 : 5 ≤ r := by have := hr.two_le; omega
  have floors (i : Fin 3) : row.certificate.floors i ≤
      (![ (p:ℚ),(q:ℚ),(r:ℚ)] : Fin 3 → ℚ) i := by
    fin_cases i
    · change (5:ℚ) ≤ (p:ℚ)
      exact_mod_cast p5
    · change (5:ℚ) ≤ (q:ℚ)
      exact_mod_cast q5
    · change (5:ℚ) ≤ (r:ℚ)
      exact_mod_cast r5
  apply sound row.certificate cert _ floors
  intro b mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  have hz' := of_decide_eq_true (List.all_eq_true.mp valid z hz)
  exact z.meets hz' hp hq hr pq pr qr (by omega) (by omega) (by omega) na nb nc layout

#print axioms Constraint.meets
#print axioms Row.excluded
end ThreePrimeResidual.ContentCensus
