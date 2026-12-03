import MagicSquareResearch.CornerEdgeCharacter
import MagicSquareResearch.CenterGaussianWords
import MagicSquareResearch.GlobalQuartetRank

/-! The three-phase exclusion for the signed Gaussian encodings of the opposite pairs. -/
namespace GlobalQuartet
open MagicSquareCenter ThreePrimeResidual MagicSquares.Witness

def cornerEdgeExponents (minus sa sb sc : Bool) : Fin 4 → ℤ :=
  ![signInt sa, signInt sb, if minus then 0 else signInt sc, if minus then signInt sc else 0]

theorem projected_corner_edge {z : Fin 4 → ℂˣ} {a b : ℚ}
    (P : ∀ j, Projects (z j) (![a,b,a+b,a-b] j))
    (nz : ∀ j : Fin 4, (![a,b,a+b,a-b] j)≠0) (minus sa sb sc : Bool) :
    (∏ j, z j ^ cornerEdgeExponents minus sa sb sc j) ≠ 1 ∧
    (∏ j, z j ^ cornerEdgeExponents minus sa sb sc j) ≠ -1 := by
  have oriented (v : ℂˣ) (s : Bool) : v^signInt s=(if s then v else v⁻¹) := by
    cases s <;> simp [signInt]
  cases minus
  · have H := signed_corner_edge_product false (hA := P 0) (hB := P 1) (hC := P 2)
      (ha := nz 0) (hb := nz 1) (hc := nz 2) sa sb sc
    simpa [Fin.prod_univ_four,cornerEdgeExponents,oriented] using H
  · have C : Projects (z 3) (a + (if true then -b else b)) := by simpa [sub_eq_add_neg] using P 3
    have N : a+(if true then -b else b)≠0 := by simpa [sub_eq_add_neg] using nz 3
    have H := signed_corner_edge_product true (hA := P 0) (hB := P 1) (hC := C)
      (ha := nz 0) (hb := nz 1) (hc := N) sa sb sc
    simpa [Fin.prod_univ_four,cornerEdgeExponents,oriented] using H

theorem grid_word_corner_edge {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2) (w : Fin 4 → GaussianInt)
    (norm : ∀ j, (w j).norm.natAbs=e^2) (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (minus sa sb sc : Bool) :
    (∏ j, gaussPhase (w j) ^ cornerEdgeExponents minus sa sb sc j) ≠ 1 ∧
    (∏ j, gaussPhase (w j) ^ cornerEdgeExponents minus sa sb sc j) ≠ -1 := by
  classical
  have nonzero (j : Fin 4) : w j≠0 := by
    intro N
    exact (pow_ne_zero 2 he.ne') (by simpa [N] using (norm j).symm)
  let z (j : Fin 4) : ℂˣ := Units.mk0 _ (gaussPhase_ne_zero (nonzero j))
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have Q (j : Fin 4) : ((directions a b j:ℤ):ℚ)/(e:ℚ)^2=(![x,y,x+y,x-y] j) := by
    fin_cases j <;> simp [x,y,directions,add_div,sub_div]
  have F : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have n := (MagicNumbers.magnitudes_of_fits distinct F).1
  have N (j) : directions a b j≠0 := by
    intro eq
    exact n j (abs_eq_zero.mp (by rw [fit,eq,abs_zero]))
  have nd (j) : (![x,y,x+y,x-y] j)≠0 := by
    rw [←Q]
    exact div_ne_zero (by exact_mod_cast N j) (by positivity)
  have P (j) : Projects (z j) (![x,y,x+y,x-y] j) := by
    have O : (w j*w j).im=offset (w j) := by simp [offset,pow_two]
    have B : Projects (z j) ((offset (w j):ℚ)/(e:ℚ)^2) := integer_phase_projects he (norm j) O
    rw [←Q]
    rcases abs_eq_abs.mp (fit j) with H|H
    · rwa [H] at B
    · obtain ⟨X,S,B⟩ := B
      rw [H] at S B
      refine ⟨-X,by simpa [neg_div] using S,?_⟩
      have A (v : ℚ) : phase (-X) v= -phase X (-v) := by simp [phase]; ring
      simpa [A,neg_div,or_comm] using B
  obtain ⟨p,q⟩ := projected_corner_edge P nd minus sa sb sc
  let v : ℂˣ := ∏ j, z j ^ cornerEdgeExponents minus sa sb sc j
  have E : (v:ℂ)=∏ j, gaussPhase (w j)^cornerEdgeExponents minus sa sb sc j := by
    simp [v,z,Units.coe_prod]
  rw [←E]
  change v≠1 at p
  change v≠ -1 at q
  exact ⟨fun h => p (Units.ext h),fun h => q (Units.ext h)⟩

#print axioms projected_corner_edge
#print axioms grid_word_corner_edge
end GlobalQuartet
