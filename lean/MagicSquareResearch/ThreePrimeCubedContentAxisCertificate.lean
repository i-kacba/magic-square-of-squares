import MagicSquareResearch.ThreePrimeCubedContentAxis
import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Interpretation of coupled axis certificates. -/
namespace ThreePrimeResidual.CubedContent
open StageTwo Physical AuditCone MagicSquareCenter
open Physical.Binary.ThreeBlock

private def Axis.betaExp (t : Axis) : ℕ := if t.sharp then 4 else if t.weighted then 1 else 2
private def Axis.gammaExp (t : Axis) : ℕ := if t.sharp then t.n else 1

def Axis.bound (t : Axis) : Bound :=
  let b : ℤ := t.betaExp
  let c : ℤ := -(t.gammaExp:ℤ)
  ⟨![![0,b,c],![0,c,b],![b,0,c],![c,0,b],![b,c,0],![c,b,0]] t.order,
    if t.sharp then ![1,0,0,0,0,0] else ![0,0,0,0,0,0]⟩

private theorem Axis.ratio (t : Axis) (D : PrimeWords) :
    mon (primeValues D) t.bound.lhs =
      (rowPrime D (axisOrder t.order 1):ℚ)^t.betaExp /
        (rowPrime D (axisOrder t.order 2):ℚ)^t.gammaExp := by
  unfold mon Axis.bound
  generalize t.order=o
  fin_cases o <;>
    norm_num [Fin.prod_univ_succ,primeValues,rowPrime,axisOrder,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,
      zpow_neg,div_eq_mul_inv,inv_pow] <;> ring

private theorem Axis.const (t : Axis) :
    mon consts t.bound.constant = if t.sharp then 2 else 1 := by
  cases h : t.sharp <;> norm_num [Axis.bound,h,mon,consts,Fin.prod_univ_succ]

theorem Axis.meets (t : Axis) (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (valid : t.shape I) : Meets (primeValues D) t.bound := by
  let b := rowPrime D (axisOrder t.order 1)
  let c := rowPrime D (axisOrder t.order 2)
  have cp : 0 < (c:ℚ) := by
    have H := (show c.Prime by
      dsimp only [c]
      generalize axisOrder t.order 2 = i
      fin_cases i
      · exact D.hp
      · exact D.hq
      · exact D.hr).pos
    exact_mod_cast H
  have E := t.inequality D range L valid
  unfold Meets
  rw [t.ratio D,t.const]
  apply (div_lt_iff₀ (pow_pos cp _)).mpr
  change (b:ℚ)^t.betaExp < (if t.sharp then 2 else 1)*(c:ℚ)^t.gammaExp
  change (if t.sharp then (b:ℤ)^4<2*(c:ℤ)^t.n else
    (if t.weighted then (b:ℤ) else (b:ℤ)^2)<(c:ℤ)) at E
  cases h : t.sharp <;> cases w : t.weighted <;>
    norm_num [Axis.betaExp,Axis.gammaExp,h,w] at E ⊢ <;> exact_mod_cast E

inductive AxisTerm
  | content (c : Content)
  | corner (i : Fin 3) (right : Bool)
  | axis (t : Axis)

def AxisTerm.Valid (I : Indices) : AxisTerm → Prop
  | .content c => c.Valid I
  | .corner i right => (CornerTerm.corner i right).Valid I
  | .axis t => t.shape I

instance (I : Indices) (term : AxisTerm) : Decidable (term.Valid I) := by
  cases term <;> unfold AxisTerm.Valid <;> infer_instance

def AxisTerm.bound : AxisTerm → Bound
  | .content c => c.bound
  | .corner i right => (CornerTerm.corner i right).bound
  | .axis t => t.bound

theorem AxisTerm.meets (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (nz : HasNonzero D I) (term : AxisTerm) (ok : term.Valid I) :
    Meets (primeValues D) term.bound := by
  cases term with
  | content c => exact c.meets D range L nz ok
  | corner i right => exact (CornerTerm.corner i right).meets D range L nz ok
  | axis t => exact t.meets D range L ok

structure AxisRow where
  p : ℕ
  q : ℕ
  r : ℕ
  terms : List AxisTerm

abbrev AxisRow.indices (row : AxisRow) : Indices := profile row.p row.q row.r

def AxisRow.certificate (row : AxisRow) : Certificate :=
  ⟨0, ![5,5,5], row.terms.map AxisTerm.bound⟩

def AxisRow.checked (row : AxisRow) : Bool :=
  decide (InRange row.indices) &&
    row.terms.all (fun c => decide (c.Valid row.indices)) &&
    checks row.certificate

theorem AxisRow.excluded (row : AxisRow) (checked : row.checked = true)
    (D : PrimeWords) (L : HasLayout D row.indices) (nz : HasNonzero D row.indices) : False := by
  simp only [AxisRow.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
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

#print axioms Axis.meets
#print axioms AxisRow.excluded
end ThreePrimeResidual.CubedContent
