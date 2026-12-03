import MagicSquareResearch.MixedAbelTraceSupportPair

/-! A regular sheet makes no residue contribution at an unramified fibre,
even if the other sheet has a pole over the same abscissa. -/
namespace MagicSquareCenter.MixedAbelTraceSupport

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation MixedAbelGlobalResidue
open MixedAbelSpecialization (Coordinate modelPolynomial rationalLeft rationalCenterIdeal)
open scoped LaurentSeries Classical

noncomputable section

private def evaluatePair {R S : Type*} [CommRing R] [CommRing S] {g : R}
    (j : R →+* S) (y : S) (E : y^2=j g) : QuadraticAlgebra R g 0 →+* S where
  toFun z := j z.re+j z.im*y
  map_zero' := by simp
  map_one' := by
    change j 1+j 0*y=1
    simp
  map_add' z w := by
    change j ((z+w).re)+j ((z+w).im)*y=(j z.re+j z.im*y)+(j w.re+j w.im*y)
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]
    ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_mul,map_add]
    linear_combination -(j z.im*j w.im)*E

variable {K : Type*} [Field K] [CharZero K]

def evaluateSheet (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) :
    FunctionPair K →+* K⸨X⸩ :=
  evaluatePair (finite a).toRingHom (ps U) E

def sheetValue (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) : Coordinate K →+* PowerSeries K :=
  evaluatePair (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K)).toRingHom U (by
    apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [map_pow]
    change (ps U)^2 = ps (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) (modelPolynomial K))
    exact E.trans (finite_poly a _))

omit [CharZero K] in
theorem evaluateSheet_coord (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) (z : Coordinate K) :
    evaluateSheet a U E (coordToPair z)=ps (sheetValue a U E z) := by
  change finite a (pRat z.re)+finite a (pRat z.im)*ps U =
    HahnSeries.ofPowerSeries ℤ K
      (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) z.re +
        aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) z.im*U)
  rw [map_add,map_mul,finite_poly,finite_poly]

omit [CharZero K] in
theorem evaluateSheet_constant (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) (c : K) :
    evaluateSheet a U E (constantPair c)=ps (PowerSeries.C c) := by
  change finite a (pRat (C c))+finite a 0*ps U=_
  rw [map_zero,zero_mul,add_zero]
  change finite a (algebraMap K[X] (RatFunc K) (C c))=_
  rw [RatFunc.algebraMap_C,finite_C]
  change algebraMap K (K⸨X⸩) c = (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.C c)
  exact HahnSeries.algebraMap_apply' ℤ c

omit [CharZero K] in
private theorem ps_nonzero_of_constant {V : PowerSeries K} (h : V.constantCoeff≠0) : ps V≠0 := by
  intro Z
  exact h ((ps_coeff_zero V).symm.trans (by rw [Z,HahnSeries.coeff_zero]))

omit [CharZero K] in
private theorem powerSeries_of_mul {L : K⸨X⸩} {P Q : PowerSeries K} (hQ : Q.constantCoeff≠0)
    (E : L*ps Q=ps P) : ∃ W : PowerSeries K, L=ps W := by
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hQ)
  refine ⟨P*(↑u⁻¹ : PowerSeries K),?_⟩
  apply mul_right_cancel₀ (ps_nonzero_of_constant hQ)
  rw [E,←map_mul,←hu,mul_assoc,Units.inv_mul,mul_one]

/-- At an ordinary sheet, a member of the cleared left ideal with nonzero
constant term supplies a regular expression for the actual function there. -/
theorem function_regular_on_sheet {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (a : K) (U : PowerSeries K) (E : (ps U)^2=finite a (pRat (modelPolynomial K)))
    {t : Affine} (ht : t∈rationalLeft x y atZero m n)
    (nonzero : (sheetValue a U E (affineToModel K t)).constantCoeff≠0) :
    ∃ V : PowerSeries K, evaluateSheet a U E (functionToPair K (f : FractionRing Affine))=ps V := by
  obtain ⟨p,_,H⟩ := function_mul_left_mem h atZero m n f rel ht
  have I := congrArg (fun z => evaluateSheet a U E (functionToPair K z)) H
  simp only [map_mul,functionToPair_affine,evaluateSheet_coord] at I
  exact powerSeries_of_mul nonzero I

private theorem log_regular_on_sheet (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) (f : FractionRing Affine)
    (c : Kˣ) (N : ℕ) {V : PowerSeries K}
    (hv : evaluateSheet a U E (functionToPair K f)=ps V) :
    ∃ W : PowerSeries K, evaluateSheet a U E (logApprox f c N)=ps W := by
  let j : PowerSeries K →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K
  let C' := PowerSeries.C.comp (Rat.castHom K)
  let z := V*PowerSeries.C ((c:K)⁻¹)-1
  refine ⟨(MixedAbelBoundary.logPartial N).eval₂ C' z,?_⟩
  have F : (evaluateSheet a U E).comp (constantPair.comp (Rat.castHom K))=j.comp C' := by
    apply RingHom.ext
    intro r
    exact evaluateSheet_constant a U E _
  have Z : evaluateSheet a U E (functionToPair K f*constantPair ((c:K)⁻¹)-1)=j z := by
    simp only [map_sub,map_mul,map_one,hv,evaluateSheet_constant,z,j]
  change evaluateSheet a U E (logApprox f c N)=j ((MixedAbelBoundary.logPartial N).eval₂ C' z)
  rw [logApprox,hom_eval₂,F,Z,hom_eval₂]

/-- The selected unramified sheet contributes zero when the principal
function is regular in its Laurent chart. -/
theorem logApprox_sheet_residue_zero_of_regular (f : FractionRing Affine)
    (a : K) (U : PowerSeries K) (E : (ps U)^2=finite a (pRat (modelPolynomial K)))
    (hn : U.constantCoeff≠0)
    (regular : ∃ V : PowerSeries K, evaluateSheet a U E (functionToPair K f)=ps V)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    let W := logApprox f c N
    residue (sheet (finite a W.re) (finite a W.im) (finite a (pRat A)) (ps U))=0 := by
  obtain ⟨V,hV⟩ := regular
  obtain ⟨P,hP⟩ := log_regular_on_sheet a U E f c N hV
  let W := logApprox (f : FractionRing Affine) c N
  let B := aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) A
  let Q : PowerSeries K := 2*U
  have Qn : Q.constantCoeff≠0 := by
    change PowerSeries.constantCoeff ((2:PowerSeries K)*U)≠0
    rw [map_mul,map_ofNat]
    exact mul_ne_zero (by norm_num) hn
  have Qeq : ps Q=2*ps U := by
    change (HahnSeries.ofPowerSeries ℤ K) (2*U)=_
    rw [map_mul,map_ofNat]
  have eq : sheet (finite a W.re) (finite a W.im) (finite a (pRat A)) (ps U)*ps Q=
      ps (P*B) := by
    rw [sheet,←Qeq,div_mul_cancel₀ _ (ps_nonzero_of_constant Qn),finite_poly]
    change evaluateSheet a U E W * ps B = HahnSeries.ofPowerSeries ℤ K (P*B)
    rw [hP,map_mul]
  obtain ⟨R,hR⟩ := powerSeries_of_mul Qn eq
  change residue (sheet (finite a W.re) (finite a W.im) (finite a (pRat A)) (ps U))=0
  rw [hR,residue_apply]
  exact ps_coeff_neg _ (by decide)

/-- The local unit criterion is supplied by the cleared principal relation. -/
theorem logApprox_sheet_residue_zero_of_left_unit {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (a : K) (U : PowerSeries K) (E : (ps U)^2=finite a (pRat (modelPolynomial K)))
    (hn : U.constantCoeff≠0) {t : Affine} (ht : t∈rationalLeft x y atZero m n)
    (un : (sheetValue a U E (affineToModel K t)).constantCoeff≠0)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    let W := logApprox (f : FractionRing Affine) c N
    residue (sheet (finite a W.re) (finite a W.im) (finite a (pRat A)) (ps U))=0 := by
  exact logApprox_sheet_residue_zero_of_regular (f : FractionRing Affine) a U E hn
    (function_regular_on_sheet h atZero m n f rel a U E ht un) c N A

omit [CharZero K] in
private theorem constant_shift (a : K) (p : K[X]) :
    (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) p).constantCoeff=p.eval a := by
  let c : PowerSeries K →ₐ[K] K :=
    { PowerSeries.constantCoeff with
      commutes' := fun a => PowerSeries.constantCoeff_C a }
  have E := (Polynomial.aeval_algHom_apply c (PowerSeries.X+PowerSeries.C a) p).symm
  change (aeval (PowerSeries.X+PowerSeries.C a) p).constantCoeff =
    aeval ((PowerSeries.X+PowerSeries.C a).constantCoeff) p at E
  rw [map_add,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_C,zero_add] at E
  exact E

def sheetCenter (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) : Affine →+* K :=
  PowerSeries.constantCoeff.comp ((sheetValue a U E).comp (affineToModel K))

theorem sheetCenter_base (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) (p : ℚ[X]) :
    sheetCenter a U E (base p)=(p.map (Rat.castHom K)).eval a := by
  change (sheetValue a U E (affineToModel K (base p))).constantCoeff=_
  rw [affineToModel_base]
  change (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) (p.map (Rat.castHom K)) +
    aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) (0:K[X]) * U).constantCoeff=_
  rw [map_zero,zero_mul,add_zero,constant_shift]

theorem sheetCenter_Y (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) :
    sheetCenter a U E Y=U.constantCoeff := by
  change (aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) ((0:ℚ[X]).map (Rat.castHom K))+
    aeval (PowerSeries.X+PowerSeries.C a : PowerSeries K) ((1:ℚ[X]).map (Rat.castHom K))*U).constantCoeff=_
  simp

/-- At least one of the two generators of the Mumford ideal survives on a
sheet outside the support of the chart. -/
def avoidsChart (a y : K) (A : Chart) : Prop :=
  (A.u.map (Rat.castHom K)).eval a≠0 ∨ y≠(A.v.map (Rat.castHom K)).eval a

theorem avoidsChart_opposite {A : Chart} {a y : K}
    (E : (A.v.map (Rat.castHom K)).eval a=y) (hn : y≠0) : avoidsChart a (-y) A := by
  right
  rw [E]
  intro F
  have Z : (2:K)*y=0 := by linear_combination -F
  exact hn ((mul_eq_zero.mp Z).resolve_left (by norm_num))

private theorem hasLeftUnit (a : K) (U : PowerSeries K)
    (E : (ps U)^2=finite a (pRat (modelPolynomial K))) {A : Chart}
    (h : avoidsChart a U.constantCoeff A) :
    ∃ t∈mumford A, sheetCenter a U E t≠0 := by
  rcases h with hu|hv
  · exact ⟨base A.u, base_mem_mumford_of_dvd dvd_rfl,
      by rw [sheetCenter_base]; exact hu⟩
  · refine ⟨Y-base A.v,Ideal.subset_span (by simp),?_⟩
    rw [map_sub,sheetCenter_base,sheetCenter_Y]
    exact sub_ne_zero.mpr hv

/-- Vanishing on a sheet off the active Mumford factors. The sign of U may be
chosen independently, so this applies to the opposite sheet of a fibre. -/
theorem logApprox_sheet_residue_zero_of_avoids {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (a : K) (U : PowerSeries K) (E : (ps U)^2=finite a (pRat (modelPolynomial K)))
    (hn : U.constantCoeff≠0)
    (he : n.toNat≠0 → avoidsChart a U.constantCoeff eleven)
    (hs : (-n).toNat≠0 → avoidsChart a U.constantCoeff seed)
    (hp : (-m).toNat≠0 → avoidsChart a U.constantCoeff (pointChart x y))
    (hb : m.toNat≠0 → atZero=true → avoidsChart a U.constantCoeff branch)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    let W := logApprox (f : FractionRing Affine) c N
    residue (sheet (finite a W.re) (finite a W.im) (finite a (pRat A)) (ps U))=0 := by
  let v := sheetCenter a U E
  let unitAt (I : Ideal Affine) := ∃ t∈I, v t≠0
  have twoprod {I J : Ideal Affine} (i : unitAt I) (j : unitAt J) : unitAt (I*J) := by
    obtain ⟨r,hr,hv⟩ := i
    obtain ⟨s,hs,hw⟩ := j
    exact ⟨r*s,Ideal.mul_mem_mul hr hs,by rw [map_mul]; exact mul_ne_zero hv hw⟩
  have power {I : Ideal Affine} (k : ℕ) (H : k≠0 → unitAt I) : unitAt (I^k) := by
    by_cases zero : k=0
    · subst k
      exact ⟨1,by simp,by simp⟩
    · obtain ⟨u,hu,hv⟩ := H zero
      exact ⟨u^k,Ideal.pow_mem_pow hu _,by rw [map_pow]; exact pow_ne_zero _ hv⟩
  have center : m.toNat≠0 → unitAt (rationalCenterIdeal atZero) := by
    intro hm
    cases atZero
    · exact ⟨1,by simp [rationalCenterIdeal],by simp⟩
    · exact hasLeftUnit a U E (hb hm rfl)
  have H : unitAt (rationalLeft x y atZero m n) :=
    twoprod (twoprod (power _ (fun k => hasLeftUnit a U E (he k)))
      (power _ (fun k => hasLeftUnit a U E (hs k))))
      (twoprod (power _ center) (power _ (fun k => hasLeftUnit a U E (hp k))))
  obtain ⟨t,ht,hu⟩ := H
  exact logApprox_sheet_residue_zero_of_left_unit h atZero m n f rel a U E hn ht hu c N A

/-- If every chart meeting the fibre has the same nonzero ordinate, the
opposite sheet makes no residue contribution for the principal relation. -/
theorem logApprox_opposite_sheet_residue_zero {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (a : K) (U : PowerSeries K) (E : (ps U)^2=finite a (pRat (modelPolynomial K)))
    {b : K} (hn : b≠0) (opposite : U.constantCoeff = -b)
    (same : ∀ A ∈ [eleven,seed,pointChart x y,branch],
      (A.u.map (Rat.castHom K)).eval a=0 → (A.v.map (Rat.castHom K)).eval a=b)
    (c : Kˣ) (N : ℕ) (D : K[X]) :
    let W := logApprox (f : FractionRing Affine) c N
    residue (sheet (finite a W.re) (finite a W.im) (finite a (pRat D)) (ps U))=0 := by
  have H (A : Chart) (mem : A ∈ [eleven,seed,pointChart x y,branch]) :
      avoidsChart a U.constantCoeff A := by
    by_cases zero : (A.u.map (Rat.castHom K)).eval a=0
    · rw [opposite]
      exact avoidsChart_opposite (same A mem zero) hn
    · exact Or.inl zero
  exact logApprox_sheet_residue_zero_of_avoids h atZero m n f rel a U E
    (by rw [opposite]; exact neg_ne_zero.mpr hn)
    (fun _ => H eleven (by simp)) (fun _ => H seed (by simp))
    (fun _ => H (pointChart x y) (by simp)) (fun _ _ => H branch (by simp)) c N D

#print axioms function_regular_on_sheet
#print axioms logApprox_sheet_residue_zero_of_regular
#print axioms logApprox_sheet_residue_zero_of_left_unit
#print axioms avoidsChart_opposite
#print axioms logApprox_sheet_residue_zero_of_avoids
#print axioms logApprox_opposite_sheet_residue_zero

end
end MagicSquareCenter.MixedAbelTraceSupport

