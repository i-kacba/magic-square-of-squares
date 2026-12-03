import MagicSquareResearch.Edge01AbelLogError
import MagicSquareResearch.Edge01AbelFiniteLog

/-! Exact annular inputs and the finite residue comparison sufficient for Abel reciprocity. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Filter Topology
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43

def ordPoles (A : ExactAnchor43) (t : O) (m k : ℤ) : List (ℤ × O) :=
  [(m,t),(-m,0),(-k,A.x-1),(k,0)]

def ramPoles (A : ExactAnchor43) (k : ℤ) : List (ℤ × O) :=
  [(-k,A.w),(k,0)]

def fieldPoles (s : List (ℤ × O)) : List (ℤ × K) := s.map fun a => (a.1,(a.2:K))

def poleFunction (s : List (ℤ × O)) : F :=
  (s.map fun a => (a.1:F)/diskFrac43 (diskFactor43 a.2)).sum

structure LogInputs (g : F) (s : List (ℤ × O)) where
  lower : ℝ
  annulus : AnnularFraction g lower
  poles_inside : ∀ a∈s, ‖(a.2:K)‖≤lower
  regularScalar : K
  regularSeries : Series
  bound : ℝ
  nonnegative : 0≤bound
  derivative_eq : logDerivative43 g=
    embedScalar regularScalar*embedSeries regularSeries+poleFunction s
  bounded_derivative : gaussBound (polarCoefficients regularScalar regularSeries (fieldPoles s))
    annulus.radius bound

def LogInputs.negIncrement {g s} (P : LogInputs g s) (i : ℤ) : K :=
  -quotientCoeff P.annulus.denom.natDegree P.annulus.numerator P.annulus.reverseInverse i

def LogInputs.derivativeCoeffs {g s} (P : LogInputs g s) : ℤ → K :=
  polarCoefficients P.regularScalar P.regularSeries (fieldPoles s)

/-- This coefficient identity is what annular representation of a finite
rational logarithm must supply. The estimates are already in LogInputs. -/
def LogInputs.finiteDerivative {g s} (P : LogInputs g s) (L : ℕ → ℕ → K) : Prop :=
  ∀ j n, -((n+1:ℕ):K)*L j n=
    P.derivativeCoeffs (-((n:ℤ)+2))-
      iterated P.negIncrement P.derivativeCoeffs j (-((n:ℤ)+2))

def diskResidue (V : Series) (L : ℕ → ℕ → K) (j : ℕ) : K :=
  ∑' n, ((PowerSeries.coeff (R:=O) n V:O):K)*L j n

private theorem LogInputs.limit {g s} (P : LogInputs g s) (V : Series) (L : ℕ → ℕ → K)
    (H : P.finiteDerivative L) :
    Tendsto (diskResidue V L) atTop
      (𝓝 (-(((fieldPoles s).map fun a => (a.1:K)*period V a.2).sum))) := by
  have sm : ∀ a∈fieldPoles s, ‖a.2‖<1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (P.poles_inside b hb).trans_lt (P.annulus.surrounds.trans P.annulus.radius_lt_one)
  have pol (n : ℕ) :
      P.derivativeCoeffs (-((n:ℤ)+2))=signedMoment (fieldPoles s) (n+1) := by
    rw [LogInputs.derivativeCoeffs,polarCoefficients,if_neg (show ¬ 0≤-((n:ℤ)+2) by omega),
      show (-(-((n:ℤ)+2))-1).toNat=n+1 by omega]
  exact period_limit_of_finite_log V (fieldPoles s) sm P.annulus.radius_pos
    P.annulus.radius_lt_one P.nonnegative
    (by simpa only [LogInputs.negIncrement,gaussBound,norm_neg] using P.annulus.small)
    P.bounded_derivative
    (by simpa only [LogInputs.negIncrement,norm_neg] using P.annulus.tail)
    pol L H

private theorem makeInputs {g : F} {s : List (ℤ × O)} {lower : ℝ} (P : AnnularFraction g lower)
    (small : ∀ a∈s, ‖(a.2:K)‖≤lower) (w : BoundedDisk43)
    (h : logDerivative43 g=diskFrac43 w+poleFunction s) : Nonempty (LogInputs g s) := by
  have H : ∀ a∈fieldPoles s, ‖a.2‖≤P.radius := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (small b hb).trans P.surrounds.le
  obtain ⟨c,W,B,hB,e,bound,_⟩ := polar_gauss w (fieldPoles s) P.radius_pos P.radius_lt_one H
  exact ⟨⟨lower,P,small,c,W,B,hB,by rwa [e] at h,bound⟩⟩

private theorem residue_zero_small {u : O} (h : reduce43 u=0) : ‖(u:K)‖<1 := by
  rw [←PadicInt.norm_def,PadicInt.norm_lt_one_iff_dvd,←Ideal.mem_span_singleton,
    ←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker]
  exact h

private theorem common_numerator {z z' den : Affine} {f : FunctionFieldˣ}
    (h : (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den)
    (h' : (f:FunctionField)=algebraMap Affine FunctionField z'/algebraMap Affine FunctionField den) :
    z=z' := by
  let d := algebraMap Affine FunctionField den
  have dn : d≠0 := by
    intro e
    change (f:FunctionField)=algebraMap Affine FunctionField z/d at h
    rw [e,div_zero] at h
    exact f.ne_zero h
  have E := congrArg (fun x : FunctionField => x*d) (h.symm.trans h')
  change (algebraMap Affine FunctionField z/d)*d=(algebraMap Affine FunctionField z'/d)*d at E
  rw [div_mul_cancel₀ _ dn,div_mul_cancel₀ _ dn] at E
  exact (IsFractionRing.injective Affine FunctionField) E

/-- Both logarithmic derivatives and their error estimates come from the
same normalized rational representative and the actual signed poles. -/
theorem principal_log_inputs (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K))
    (rr : reduce43 r=1) (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ (c : Kˣ) (z : Affine),
      let den := A.denominator x m k
      (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den ∧
      Nonempty (LogInputs (normalizedDisk A.ordinary.finiteDisk z den c) (ordPoles A (r-1) m k)) ∧
      Nonempty (LogInputs (normalizedDisk A.branch.finiteDisk z den c) (ramPoles A k)) := by
  have hq : ‖((r-1:O):K)‖<1 := residue_zero_small (by rw [map_sub,rr,map_one,sub_self])
  have ha : ‖((A.x-1:O):K)‖<1 := residue_zero_small (by
    rw [map_sub,map_one,←residue_compatible,A.ordinary_x_residue]
    decide +kernel)
  have hb : ‖(A.w:K)‖<1 := residue_zero_small (by
    rw [←residue_compatible,A.branch_y_residue]
    decide +kernel)
  let lower := max (max ‖((r-1:O):K)‖ ‖((A.x-1:O):K)‖) ‖(A.w:K)‖
  have lo : lower<1 := max_lt (max_lt hq ha) hb
  have lo0 : 0≤lower := (norm_nonneg _).trans (le_max_right ..)
  have ordsm : ∀ p∈ordPoles A (r-1) m k, ‖(p.2:K)‖≤lower := by
    intro p hp
    simp only [ordPoles,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact (le_max_left ..).trans (le_max_left ..)
    · simpa only [PadicInt.coe_zero,norm_zero] using lo0
    · exact (le_max_right ..).trans (le_max_left ..)
    · simpa only [PadicInt.coe_zero,norm_zero] using lo0
  have ramsm : ∀ p∈ramPoles A k, ‖(p.2:K)‖≤lower := by
    intro p hp
    simp only [ramPoles,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact le_max_right ..
    · simpa only [PadicInt.coe_zero,norm_zero] using lo0
  obtain ⟨c,z,repr,⟨P⟩,⟨Q⟩⟩ := principal_annular_fractions A h yn rx sy rr rs rel lo
  obtain ⟨z',U,V,repr',ord,ram⟩ := A.principal_log_derivatives h yn rx sy rr rs rel
  have same := common_numerator repr repr'
  subst z'
  refine ⟨c,z,repr,makeInputs P ordsm U ?_,makeInputs Q ramsm V ?_⟩
  · rw [normalizedDisk, show embedScalar (c:K) = diskFrac43 (diskScalar43 (c:K)) from rfl,
      logDerivative43_div_scalar,ord]
    simp only [poleFunction,ordPoles,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Int.cast_neg,neg_div,add_zero]
    ring
  · rw [normalizedDisk, show embedScalar (c:K) = diskFrac43 (diskScalar43 (c:K)) from rfl,
      logDerivative43_div_scalar,ram]
    simp only [poleFunction,ramPoles,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Int.cast_neg,neg_div,add_zero]
    ring

/-- What the comparison with the global residue theorem has to supply:
the actual finite logarithm coefficients in each annulus and the two
vanishing sums of residues of the same global finite approximants. -/
structure FiniteTrace {g₀ g₁ : F} {s₀ s₁ : List (ℤ × O)}
    (A : ExactAnchor43) (P : LogInputs g₀ s₀) (Q : LogInputs g₁ s₁) where
  ordinary : ℕ → ℕ → K
  branch : ℕ → ℕ → K
  fundamental_ordinary : P.finiteDerivative ordinary
  fundamental_branch : Q.finiteDerivative branch
  first_sum : ∀ j, diskResidue A.ordinary.A ordinary j+diskResidue A.branch.A branch j=0
  second_sum : ∀ j, diskResidue A.ordinary.B ordinary j+diskResidue A.branch.B branch j=0

def TraceMatching43 (A : ExactAnchor43) : Prop :=
  ∀ (x y : ℚ), ∀ h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x, ∀ yn : y≠0,
  ∀ (r s : O), (r:K)=(x:K) → (s:K)=(y:K) → reduce43 r=1 → reduce43 s=3 →
  ∀ (m k : ℤ) (f : FunctionFieldˣ),
    A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m →
  ∀ (c : Kˣ) (z : Affine),
    let den := A.denominator x m k
    (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField den →
  ∀ (P : LogInputs (normalizedDisk A.ordinary.finiteDisk z den c) (ordPoles A (r-1) m k))
    (Q : LogInputs (normalizedDisk A.branch.finiteDisk z den c) (ramPoles A k)),
    Nonempty (FiniteTrace A P Q)

theorem principal_abel_of_trace_matching (A : ExactAnchor43) (trace : TraceMatching43 A) :
    PrincipalAbel43 A.ideal A.ordinary A.L₀ A.L₁ := by
  intro x y h yn r s rx sy rr rs m k f rel
  obtain ⟨c,z,repr,⟨P⟩,⟨Q⟩⟩ := principal_log_inputs A h yn rx sy rr rs rel
  obtain ⟨C⟩ := trace x y h yn r s rx sy rr rs m k f rel c z repr P Q
  have result (U V : Series) (L : O)
      (el : (L:K)=(period U ((A.x-1:O):K)+period V (A.w:K))/43)
      (sum : ∀ j, diskResidue U C.ordinary j+diskResidue V C.branch j=0) :
      (m:K)*period U ((r-1:O):K)=(k:K)*43*(L:K) := by
    have H := (P.limit U C.ordinary C.fundamental_ordinary).add
      (Q.limit V C.branch C.fundamental_branch)
    have J : Tendsto (fun j => diskResidue U C.ordinary j+diskResidue V C.branch j) atTop (𝓝 (0:K)) := by
      simpa only [sum] using (tendsto_const_nhds (f:=atTop) (x:=(0:K)))
    have eq := tendsto_nhds_unique H J
    have ord : fieldPoles (ordPoles A (r-1) m k)=A.ordinaryPoles ((r-1:O):K) m k := rfl
    have ram : fieldPoles (ramPoles A k)=A.branchPoles k := rfl
    rw [ord,ram,A.signed_periods ((r-1:O):K) m k U V L el] at eq
    exact (sub_eq_zero.mp eq).symm
  exact ⟨result _ _ _ A.first_period C.first_sum,result _ _ _ A.second_period C.second_sum⟩

#print axioms principal_log_inputs
#print axioms principal_abel_of_trace_matching

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

