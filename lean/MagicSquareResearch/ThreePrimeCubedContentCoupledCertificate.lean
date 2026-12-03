import MagicSquareResearch.ThreePrimeCubedContentCoupledPair

/-! Replay multiplicative contradictions using the two simple-prime
projections of the same four signed physical offsets. -/
namespace ThreePrimeResidual.CubedContent.Coupled
open MagicSquareCenter StageTwo Physical AuditCone
open Physical.Binary.ThreeBlock

private def PairSpec.degree (P : PairSpec) : ℤ := if skew P.m P.i P.j then 2 else 1

def PairSpec.bound (P : PairSpec) : Bound :=
  let d := P.degree
  let a := -(P.u:ℤ)*d
  let b := -(P.v:ℤ)*d
  let c := if skew P.m P.i P.j then 2 else 4
  ⟨if P.atR then ![a,b,c] else ![a,c,b],
    if skew P.m P.i P.j then ![-1,-1,0,0,0,0] else ![1,0,0,0,0,0]⟩

private theorem PairSpec.ratio (P : PairSpec) (D : PrimeWords) :
    mon (primeValues D) P.bound.lhs =
    (activePrime D P.atR:ℚ)^(if skew P.m P.i P.j then (2:ℕ) else 4) /
      ((D.p:ℚ)^P.u*(otherPrime D P.atR:ℚ)^P.v)^(if skew P.m P.i P.j then (2:ℕ) else 1) := by
  cases h : P.atR <;> cases k : skew P.m P.i P.j <;>
    norm_num [mon,PairSpec.bound,PairSpec.degree,h,k,Fin.prod_univ_succ,
      primeValues,activePrime,otherPrime,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead,Matrix.vecTail,zpow_neg,zpow_mul,div_eq_mul_inv,inv_pow,mul_pow] <;> ring

private theorem PairSpec.constant (P : PairSpec) :
    mon consts P.bound.constant = if skew P.m P.i P.j then (1:ℚ)/6 else 2 := by
  cases k : skew P.m P.i P.j <;> norm_num [PairSpec.bound,k,mon,consts,Fin.prod_univ_succ]

theorem PairSpec.meets (P : PairSpec) (D : PrimeWords) {I : Indices} (range : InRange I)
    {σ : Fin 4 → Bool} (L : Both (signedOffsets (words D I) σ)) (valid : P.Valid I) :
    Meets (primeValues D) P.bound := by
  have p : 0<(D.p:ℚ) := by exact_mod_cast D.hp.pos
  have t : 0<(otherPrime D P.atR:ℚ) := by
    cases h : P.atR
    · simpa [otherPrime,h] using (show (0:ℚ)<D.r by exact_mod_cast D.hr.pos)
    · simpa [otherPrime,h] using (show (0:ℚ)<D.q by exact_mod_cast D.hq.pos)
  have E := P.height D range L valid
  unfold Meets
  rw [P.ratio D,P.constant]
  apply (div_lt_iff₀ (pow_pos (mul_pos (pow_pos p _) (pow_pos t _)) _)).mpr
  cases k : skew P.m P.i P.j
  · simp only [k,Bool.false_eq_true,if_false] at E
    norm_num [PairSpec.degree,k]
    exact_mod_cast E
  · simp only [k,if_true] at E
    norm_num [PairSpec.degree,k]
    have H : 6*(activePrime D P.atR:ℚ)^2 <
        ((D.p:ℚ)^P.u*(otherPrime D P.atR:ℚ)^P.v)^2 := by exact_mod_cast E
    linarith only [H]

inductive Term
  | axis (a : AxisTerm)
  | pair (P : PairSpec)

def Term.Valid (I : Indices) : Term → Prop
  | .axis a => a.Valid I
  | .pair P => P.Valid I

instance (I : Indices) (term : Term) : Decidable (term.Valid I) := by
  cases term <;> unfold Term.Valid <;> infer_instance

def Term.bound : Term → Bound
  | .axis a => a.bound
  | .pair P => P.bound

structure Row where
  code : ProfileCode
  terms : List Term

def Row.certificate (row : Row) : Certificate :=
  ⟨0, ![5,5,5], row.terms.map Term.bound⟩

def Row.checked (row : Row) : Bool :=
  decide (InRange row.code.indices) &&
    row.terms.all (fun c => decide (c.Valid row.code.indices)) &&
    checks row.certificate

theorem Row.excluded (row : Row) (checked : row.checked = true)
    (D : PrimeWords) (L : HasLayout D row.code.indices) (nz : HasNonzero D row.code.indices) :
    False := by
  simp only [Row.checked,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨range,valid⟩,cert⟩ := checked
  obtain ⟨σ,H⟩ := signed_layout L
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
  have ok := of_decide_eq_true (List.all_eq_true.mp valid c hc)
  cases c with
  | axis a => exact a.meets D range L nz ok
  | pair P => exact P.meets D range H ok

#print axioms PairSpec.meets
#print axioms Row.excluded
end ThreePrimeResidual.CubedContent.Coupled
