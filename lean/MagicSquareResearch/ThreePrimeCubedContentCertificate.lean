import MagicSquareResearch.ThreePrimeCubedContent

/-! Interpretation of common-content certificates for cubed profiles. -/
namespace ThreePrimeResidual.CubedContent
open AuditCone Physical StageTwo MagicSquareCenter
open Physical.Binary.ThreeBlock

/-- Each row consists of four decimal digits, with leading zeros allowed. -/
def profile (p q r : ℕ) : Indices := fun j i =>
  (![p,q,r] : Fin 3 → ℕ) i / 10^(3-j.val) % 10

structure Content where
  deleted : Fin 4
  flip : Fin 3 → Bool
  side : Fin 3 → Bool
  u : ℕ
  v : ℕ
  w : ℕ

def Content.Valid (I : Indices) (c : Content) : Prop :=
  c.u ≤ minExponent I 0 c.deleted c.flip (c.side 0) ∧
  c.v ≤ minExponent I 1 c.deleted c.flip (c.side 1) ∧
  c.w ≤ minExponent I 2 c.deleted c.flip (c.side 2)

instance (I : Indices) (c : Content) : Decidable (c.Valid I) := by
  unfold Content.Valid
  infer_instance

private def constant (o : Fin 4) : Fin 6 → ℤ :=
  if o.val < 2 then ![1,0,0,0,0,0] else ![0,1,0,0,0,0]

def Content.bound (c : Content) : Bound :=
  ⟨![((c.u*2:ℕ):ℤ)-6,((c.v*2:ℕ):ℤ)-2,((c.w*2:ℕ):ℤ)-2], constant c.deleted⟩

private theorem const_content (o : Fin 4) :
    mon consts (constant o) = (K o : ℚ) := by
  fin_cases o <;> norm_num [mon,consts,constant,K,Fin.prod_univ_succ]

private theorem ratio (p q r : ℚ) (P : p≠0) (Q : q≠0) (R : r≠0) (u v w : ℕ) :
    mon ![p,q,r] ![((u*2:ℕ):ℤ)-6,((v*2:ℕ):ℤ)-2,((w*2:ℕ):ℤ)-2] =
      (p^u*q^v*r^w)^2/(p^6*q^2*r^2) := by
  simp [mon,Fin.prod_univ_succ,zpow_sub₀ P,zpow_sub₀ Q,zpow_sub₀ R,
    div_mul_div_comm,mul_pow,zpow_mul,mul_assoc]

abbrev HasLayout (D : PrimeWords) (I : Indices) :=
  Layout (offset (words D I 0)) (offset (words D I 1))
    (offset (words D I 2)) (offset (words D I 3))

abbrev HasNonzero (D : PrimeWords) (I : Indices) :=
  ∀ j, offset (words D I j) ≠ 0

def primeValues (D : PrimeWords) : Fin 3 → ℚ := ![D.p,D.q,D.r]

theorem Content.meets (D : PrimeWords) {I : Indices} (range : InRange I)
    (L : HasLayout D I) (nz : HasNonzero D I) (c : Content) (h : c.Valid I) :
    Meets (primeValues D) c.bound := by
  have P : 0 < (D.p:ℚ) := by exact_mod_cast D.hp.pos
  have Q : 0 < (D.q:ℚ) := by exact_mod_cast D.hq.pos
  have R : 0 < (D.r:ℚ) := by exact_mod_cast D.hr.pos
  have E := exponent_bound D range L nz c.deleted c.flip (c.side 0) (c.side 1) (c.side 2)
    c.u c.v c.w h.1 h.2.1 h.2.2
  have E' : ((D.p:ℚ)^c.u*D.q^c.v*D.r^c.w)^2 <
      (K c.deleted:ℚ)*((D.p:ℚ)^6*D.q^2*D.r^2) := by exact_mod_cast E
  change mon ![(D.p:ℚ),(D.q:ℚ),(D.r:ℚ)]
    ![((c.u*2:ℕ):ℤ)-6,((c.v*2:ℕ):ℤ)-2,((c.w*2:ℕ):ℤ)-2] <
      mon consts (constant c.deleted)
  rw [ratio _ _ _ P.ne' Q.ne' R.ne',const_content]
  exact (div_lt_iff₀ (by positivity)).mpr E'

structure Row where
  p : ℕ
  q : ℕ
  r : ℕ
  terms : List Content

abbrev Row.indices (row : Row) : Indices := profile row.p row.q row.r

def Row.certificate (row : Row) : Certificate :=
  ⟨0, ![5,5,5], row.terms.map Content.bound⟩

instance (I : Indices) : Decidable (InRange I) := by
  unfold InRange
  infer_instance

def Row.checked (row : Row) : Bool :=
  decide (InRange row.indices) &&
    row.terms.all (fun c => decide (c.Valid row.indices)) &&
    checks row.certificate

theorem Row.excluded (row : Row) (checked : row.checked = true)
    (D : PrimeWords) (L : HasLayout D row.indices) (nz : HasNonzero D row.indices) : False := by
  simp only [Row.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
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

/-- The excluded words are attached to the original board's four opposite pairs.
The pair order is immaterial within the two diagonals and within the two axes. -/
theorem excluded_of_lines {I : Indices} {D : PrimeWords}
    (exclude : HasLayout D I → HasNonzero D I → False)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} (lines : Lines g s) (distinct : g.Injective2)
    (fit : Fits (words D I) (g 0 0 - g 1 1) (g 0 2 - g 1 1)) : False := by
  have board := ((lines_iff g s).mp lines).2
  exact exclude (MagicNumbers.layout_of_fits fit)
    (MagicNumbers.magnitudes_of_fits (board ▸ distinct) fit).1

theorem fits_of_represents {D : PrimeWords} {I : Indices} {x y : ℤ}
    (rep : Represents (generators D) exponents I x y) : Fits (words D I) x y :=
  ⟨Or.inl ⟨rep 0,rep 1⟩,Or.inl ⟨rep 2,rep 3⟩⟩

#print axioms Content.meets
#print axioms Row.excluded
#print axioms excluded_of_lines
end ThreePrimeResidual.CubedContent
