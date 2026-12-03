import MagicSquareResearch.EFECompositePrimitive
import MagicSquareResearch.EFEScaledRecovery
import MagicSquareResearch.EFEPhaseTorus

/-! The arithmetic transfer from EFE phase points to composite-block roots. -/
namespace ThreePrimeResidual.EFEComposite
open FullPrime EFEFullPrime EFEExceptional EFEPhaseFibers

def HasLayout (m : Matrix) (a b c : G) : Prop :=
  let d := fun i => offset (EFEFullPrime.column (fullPattern m) a b c i)
  Layout (d 0) (d 1) (d 2) (d 3)

theorem orientation_of_layout (m : Matrix) {a b c : G} (h : HasLayout m a b c) :
    ∃ o, Oriented m o a b c := by
  unfold HasLayout at h
  dsimp only at h
  rw [←full_columns_eq,columns_eq] at h
  exact signed_layout h

theorem primitive_norm_of_composite_error {b S : G} (bp : Primitive b) (bo : Odd (normZ b))
    (nz : S≠0) (h : proj (b^4) S=0) :
    primitiveNorm S=(normZ b).toNat^4 := by
  have B : (normZ b).natAbs=(normZ b).toNat := by
    have nonneg : 0≤normZ b := by unfold normZ; positivity
    omega
  rw [primitive_norm_of_parallel (primitive_pow bp bo 4) nz h,normZ_pow,Int.natAbs_pow,B]

theorem error_norm_of_orientation (m : Matrix) (o : Orientation) {a b c : G}
    (bp : Primitive b) (ao : Odd (normZ a)) (bo : Odd (normZ b)) (co : Odd (normZ c))
    (h : Oriented m o a b c) :
    let z := strippedColumn (fullPattern m) a c
    let s := frameSign m 1 o.delta
    let t := frameSign m 2 o.eps
    primitiveNorm (errorPlus z s t)=(normZ b).toNat^4 := by
  dsimp only
  exact primitive_norm_of_composite_error bp bo
    (EFEScaled.errorPlus_ne_zero_at_odd (fullPattern m) ao co _ _)
    (signed_to_projections m o h).1

theorem candidate_of_composite_layout (m : Matrix) {a b c : G}
    (bp : Primitive b) (ao : Odd (normZ a)) (bo : Odd (normZ b)) (co : Odd (normZ c))
    (h : HasLayout m a b c) : (normZ b).toNat^4 ∈ candidates (fullPattern m) a c := by
  obtain ⟨o,oriented⟩ := orientation_of_layout m h
  exact Finset.mem_image.mpr
    ⟨(frameSign m 1 o.delta,frameSign m 2 o.eps),Finset.mem_univ _,
      error_norm_of_orientation m o bp ao bo co oriented⟩

/-- Only the three specific EFE block rows enter this realization. -/
structure Realization (m : Matrix) (a b c : G) : Prop where
  ap : Primitive a
  bp : Primitive b
  cp : Primitive c
  ao : Odd (normZ a)
  bo : Odd (normZ b)
  co : Odd (normZ c)
  ag : 1<normZ a
  bg : 1<normZ b
  cg : 1<normZ c
  ab : (normZ a).natAbs.Coprime (normZ b).natAbs
  ac : (normZ a).natAbs.Coprime (normZ c).natAbs
  bc : (normZ b).natAbs.Coprime (normZ c).natAbs
  layout : HasLayout m a b c

def centerRoot (a b c : G) : ℕ := (normZ a).toNat^2*(normZ b).toNat*(normZ c).toNat

theorem phase_point_of_realization {m : Matrix} {a b c : G} (h : Realization m a b c) :
    ∃ s t v, (phase a,phase c) ∈ EFEPhaseTorus.points (fullPattern m) s t v := by
  obtain ⟨o,oriented⟩ := orientation_of_layout m h.layout
  let s := frameSign m 1 o.delta
  let t := frameSign m 2 o.eps
  let v := frameSign m 3 o.eta
  have det : EFECoordinate.determinant (fullPattern m) a c s t v=0 :=
    signed_to_determinant m o oriented (pow_ne_zero _ (nonzero_of_norm_gt h.bg))
  have axes := phase_product_off_axes h.ap h.cp h.ao h.co h.ag h.cg h.ac
  refine ⟨s,t,v,phase_ne_zero h.ag,phase_ne_zero h.cg,axes.1,axes.2,?_⟩
  exact EFEPhaseTorus.equation_of_det (fullPattern m) (nonzero_of_norm_gt h.ag)
    (nonzero_of_norm_gt h.cg) s t v det

def rootsAt (m : Matrix) (x y : K) : Set ℕ :=
  {e | ∃ a b c : G, Realization m a b c ∧ phase a=x ∧ phase c=y ∧ e=centerRoot a b c}

def rootSet (m : Matrix) : Set ℕ :=
  {e | ∃ a b c : G, Realization m a b c ∧ e=centerRoot a b c}

theorem rootsAt_subset_rootsFor (m : Matrix) {a₀ c₀ : G}
    (ap₀ : Primitive a₀) (cp₀ : Primitive c₀) (ao₀ : Odd (normZ a₀)) (co₀ : Odd (normZ c₀))
    (ag₀ : 1<normZ a₀) (cg₀ : 1<normZ c₀) :
    rootsAt m (phase a₀) (phase c₀) ⊆ rootsFor (fullPattern m) a₀ c₀ := by
  rintro e ⟨a,b,c,h,ax,cy,he⟩
  have A := norm_of_equal_phase h.ap ap₀ h.ao ao₀ h.ag ag₀ ax
  have C := norm_of_equal_phase h.cp cp₀ h.co co₀ h.cg cg₀ cy
  have ds := EFEScaled.stripped_eq_of_directions (fullPattern m)
    (direction_of_equal_phase h.ap ap₀ h.ao ao₀ h.ag ag₀ ax)
    (direction_of_equal_phase h.cp cp₀ h.co co₀ h.cg cg₀ cy)
  have cand := candidate_of_composite_layout m h.bp h.ao h.bo h.co h.layout
  have eq : candidates (fullPattern m) a c=candidates (fullPattern m) a₀ c₀ := by
    unfold candidates
    rw [ds]
  rw [eq] at cand
  refine ⟨(normZ b).toNat,cand,?_⟩
  change (normZ a₀).toNat^2*(normZ b).toNat*(normZ c₀).toNat=e
  rw [←A,←C,he,centerRoot]

theorem finite_roots_at (m : Matrix) (x y : K) : (rootsAt m x y).Finite := by
  rcases (rootsAt m x y).eq_empty_or_nonempty with H|⟨e,he⟩
  · rw [H]; exact Set.finite_empty
  obtain ⟨a,b,c,h,ax,cy,_⟩ := he
  rw [←ax,←cy]
  exact (finite_rootsFor (fullPattern m) a c).subset
    (rootsAt_subset_rootsFor m h.ap h.cp h.ao h.co h.ag h.cg)

/-- Finiteness of the phase sets gives finiteness of composite EFE roots. -/
theorem finite_roots_of_finite_points (m : Matrix)
    (fin : ∀ s t v, (EFEPhaseTorus.points (fullPattern m) s t v).Finite) :
    (rootSet m).Finite := by
  let T := ⋃ (s : Bool), ⋃ (t : Bool), ⋃ (v : Bool), EFEPhaseTorus.points (fullPattern m) s t v
  have Tf : T.Finite := Set.finite_iUnion (fun s => Set.finite_iUnion (fun t => Set.finite_iUnion (fin s t)))
  apply (Tf.biUnion (fun z _ => finite_roots_at m z.1 z.2)).subset
  rintro e ⟨a,b,c,h,he⟩
  obtain ⟨s,t,v,hv⟩ := phase_point_of_realization h
  refine Set.mem_iUnion₂.mpr ⟨(phase a,phase c),?_,⟨a,b,c,h,rfl,rfl,he⟩⟩
  exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨v,hv⟩⟩⟩

theorem finite_all_roots_of_finite_points
    (fin : ∀ m s t v, (EFEPhaseTorus.points (fullPattern m) s t v).Finite) :
    (rootSet .first ∪ rootSet .second ∪ rootSet .third ∪ rootSet .fourth).Finite :=
  (((finite_roots_of_finite_points .first (fin .first)).union
    (finite_roots_of_finite_points .second (fin .second))).union
    (finite_roots_of_finite_points .third (fin .third))).union
    (finite_roots_of_finite_points .fourth (fin .fourth))

#print axioms primitive_norm_of_composite_error
#print axioms candidate_of_composite_layout
#print axioms phase_point_of_realization
#print axioms finite_roots_at
#print axioms finite_all_roots_of_finite_points
end ThreePrimeResidual.EFEComposite

