import MagicSquareResearch.TripleLightDenominatorProduct
import MagicSquareResearch.TripleLightSixAllHalfBlocks

/-! Recognition of the all-half case directly from a physical denominator. -/
namespace MagicSquareCenter.TripleLightDenominators
open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations OffsetProductOverlap AllDepthTripleLight

/-- On the same prime rows that represent the physical words, a doubled
denominator equal to the primitive root forces half weight at every prime. -/
theorem all_half_of_denominator {d : ℕ} {a b : ℤ} (dp : 0<d)
    (prim : Primitive (grid ((d:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((d:ℤ)^2) a b i j))
    (π : d.primeFactors → G) (idx : d.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (B : ∀ i j, idx i j≤2*d.factorization i)
    (cols : ∀ j, |offset (columnWords π (fun i => d.factorization i) idx j)|=|directions a b j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (tag : d.primeFactors → Fin 4) (half r : d.primeFactors → Bool)
    (rows : ∀ i j, (signInt (r i):ℚ)*(signInt (columnSign h sg j):ℚ)*weight (d.factorization i) (idx i j)
      = pattern h (tag i) (half i) j)
    (dh : offsetDens d a b h=d) : ∀ i, half i=true := by
  intro i
  have W := OffsetDenominator.physical_weight_recovery dp prim sq π idx N B cols
  have V := congrArg (fun M : Matrix d.primeFactors (Fin 4) ℚ => M i h) W
  change |weight (d.factorization i) (idx i h)|=
    ((offsetDens d a b h).factorization i:ℚ)/(2*(d.factorization i:ℚ)) at V
  have ab (s t : Bool) (x : ℚ) : |(signInt s:ℚ)*(signInt t:ℚ)*x|=|x| := by
    cases s <;> cases t <;> simp [signInt]
  have E := congrArg abs (rows i h)
  rw [ab,V,dh] at E
  cases H : half i
  · have pos : (0:ℚ)<(d.factorization i:ℚ) := by exact_mod_cast BinaryDepthPhase.depth_pos dp i
    norm_num [pattern,H] at E
    field_simp at E
    linarith
  · rfl

/-- Equality in the lower bound for the heavy denominator is detected
by the other three denominators, in any common square scale. -/
theorem full_lights_iff {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let L := cornerLCM D
    L.sqrt≤D h ∧ (D h=L.sqrt ↔ ∀ j, j≠h → D j=L) := by
  intro D L
  let T := (Finset.univ : Finset (Fin 4)).erase h
  have count : T.card=3 := by simp [T]
  obtain ⟨prod,gcd,div,_⟩ := denominator_product_laws lines center distinct sq w wn fit h sg rel
  change D h*(∏ j,D j)=L^4 at prod
  change D h*fourGCD D=L at gcd
  change fourGCD D∣D h at div
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,_,dp,_,_,_,_,_,_,den,lcm,_⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  change D=offsetDens d u v at den
  change L=d^2 at lcm
  have Lpos : 0<L := by rw [lcm]; positivity
  have bound (j) : D j≤L := by
    rw [den,lcm]
    change (normalizedCorner d (directions u v j)).den≤d^2
    rw [corner_den dp]; exact Nat.div_le_self _ _
  have dhpos : 0<D h := Rat.den_pos _
  have ble := Nat.le_of_dvd dhpos div
  have power : D h^2*(∏ j ∈ T,D j)=L^4 := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ h)] at prod
    dsimp only [T]
    linear_combination prod
  have S : L.sqrt=d := by rw [lcm,Nat.sqrt_eq']
  rw [S]
  refine ⟨by nlinarith [Nat.mul_le_mul_left (D h) ble],?_⟩
  have cancel (E : D h=d) : (∏ j ∈ T,D j)=L^3 := by
    rw [E,←lcm] at power
    exact Nat.eq_of_mul_eq_mul_left Lpos (by linear_combination power)
  constructor
  · intro E j ne
    by_contra notFull
    have stricter := Finset.prod_lt_prod (s:=T) (f:=D) (g:=fun _ => L)
      (fun i _ => (Rat.den_pos _ : 0<D i)) (fun i _ => bound i)
      ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩,lt_of_le_of_ne (bound j) notFull⟩
    rw [cancel E,Finset.prod_const,count] at stricter
    exact (lt_irrefl _) stricter
  · intro full
    have fullprod : (∏ j ∈ T,D j)=L^3 := by
      calc
        _ = ∏ _j ∈ T,L := Finset.prod_congr rfl (fun j mem => full j (Finset.mem_erase.mp mem).1)
        _ = _ := by rw [Finset.prod_const,count]
    rw [fullprod] at power
    have eq : D h^2=L := Nat.eq_of_mul_eq_mul_right (pow_pos Lpos 3) (by linear_combination power)
    exact Nat.pow_left_injective (by decide : 2≠0) (eq.trans lcm)

#print axioms full_lights_iff

/-- At every height a heavy denominator equal to the primitive root belongs to an edge. -/
theorem all_half_forces_edge {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let L := cornerLCM D
    D h=L.sqrt → 2≤h.val := by
  intro D L eq
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,z,dp,prim,inj,square,norm,fits,equal,den,lcm,_⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  change D=offsetDens d u v at den
  change L=d^2 at lcm
  rw [lcm,Nat.sqrt_eq'] at eq
  obtain ⟨π,idx,unit,N,B,U,F,sub,_⟩ := physical_word_phase_relations dp prim inj square z norm fits
  have cols (j) : |offset (columnWords π (fun i => d.factorization i) idx j)|=|directions u v j| := by
    rw [←abs_offset_unit_mul (U j),←F,fits]
  obtain ⟨tag,half,orient,light,rows,_⟩ := physical_rows dp prim square π idx N B cols h sg (sub (equal ▸ rel))
  have allHalf := all_half_of_denominator dp prim square π idx N B cols h sg tag half orient rows (den ▸ eq)
  by_contra! corner
  exact TripleLightSixAllHalf.physical_composite_corner_excluded dp prim inj square π idx N B cols h sg
    tag orient light corner (fun i j => by simpa only [allHalf i] using rows i j)

/-- A doubled corner requires a genuine denominator drop at a light direction. -/
theorem heavy_corner_requires_partial_light {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (h : Fin 4) (sg : Fin 4 → Bool) (rel : (fun j => (coefficient h sg j : ℚ))∈torsionRelations w) :
    let D := offsetDens e (g 0 0-g 1 1) (g 0 2-g 1 1)
    let L := cornerLCM D
    h.val<2 → L.sqrt<D h ∧ ∃ j, j≠h ∧ D j<L := by
  intro D L corner
  obtain ⟨bound,iff⟩ := full_lights_iff lines center distinct sq w wn fit h sg rel
  change L.sqrt≤D h at bound
  change D h=L.sqrt ↔ ∀ j, j≠h → D j=L at iff
  have ne : D h≠L.sqrt := fun E => (Nat.not_le_of_lt corner)
    (all_half_forces_edge lines center distinct sq w wn fit h sg rel E)
  refine ⟨lt_of_le_of_ne bound (Ne.symm ne),?_⟩
  have missing : ¬∀ j, j≠h → D j=L := fun all => ne (iff.mpr all)
  push Not at missing
  obtain ⟨j,jh,diff⟩ := missing
  obtain ⟨he,board⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d,u,v,_,dp,_,_,_,_,_,_,den,lcm,_⟩ :=
    DoubleDepthCorners.primitive_denominators_and_phases he (board ▸ distinct) (board ▸ sq) w wn fit
  change D=offsetDens d u v at den
  change L=d^2 at lcm
  refine ⟨j,jh,lt_of_le_of_ne ?_ diff⟩
  rw [den,lcm]
  change (normalizedCorner d (directions u v j)).den≤d^2
  rw [corner_den dp]; exact Nat.div_le_self _ _

#print axioms heavy_corner_requires_partial_light
#print axioms all_half_of_denominator
#print axioms all_half_forces_edge
end MagicSquareCenter.TripleLightDenominators
