import MagicSquareResearch.EdgeEdgeProgressionEdge
import MagicSquareResearch.CornerProgression
import MagicSquareResearch.CornerEdgeMatrix

/-! The three weights on the physical Gaussian words and valuation columns. -/
namespace GlobalQuartet
open ThreePrimeResidual MagicSquareCenter EdgeEdgeProgression

def edgeEdgeProgressionCoeff (doubled i : Fin 3) (s : Bool) : ℤ :=
  signInt s * ((if doubled=i then (2:ℕ) else 1):ℤ)

/-- The relative positions are the first edge, second edge, and selected
corner. The unselected corner has coefficient zero. -/
def edgeEdgeProgressionExponents (other : Bool) (doubled : Fin 3) (su sv sw : Bool) :
    Fin 4 → ℤ :=
  ![if other then 0 else edgeEdgeProgressionCoeff doubled 2 sw,
    if other then edgeEdgeProgressionCoeff doubled 2 sw else 0,
    edgeEdgeProgressionCoeff doubled 0 su, edgeEdgeProgressionCoeff doubled 1 sv]

private theorem append_corner {A W : ℂˣ} {m : ℚ}
    (no : ¬Projects A m) (p : Projects W m) : A*W≠1 ∧ A*W≠ -1 := by
  have E : A=(A*W)*W⁻¹ := by group
  have P := inverse_projects p
  constructor
  · intro eq
    have K : A=W⁻¹ := by simpa [eq] using E
    exact no (K ▸ P)
  · intro eq
    have K : A= -W⁻¹ := by simpa [eq] using E
    exact no (K ▸ negative_projects P)

/-- Any placement of the doubled exponent in the edge-edge-corner triple. -/
theorem projected_edge_edge_progression {U V W : ℂˣ} {c d : ℚ} (other : Bool)
    (u : Projects U c) (v : Projects V d)
    (w : Projects W ((c+(if other then -d else d))/2))
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (nc : c≠0) (nd : d≠0) (distinct : |c|≠|d|) (doubled : Fin 3) :
    let T := U^(if doubled=0 then (2:ℕ) else 1) *
      V^(if doubled=1 then (2:ℕ) else 1) * W^(if doubled=2 then (2:ℕ) else 1)
    T≠1 ∧ T≠ -1 := by
  let t := if other then -d else d
  have v' : Projects V t := by
    cases other <;> first | exact v | exact projects_neg_coordinate v
  have nt : t≠0 := by cases other <;> simp [t,nd]
  have sep : |c|≠|t| := by cases other <;> simpa [t] using distinct
  have avg : Projects W ((c+t)/2) := w
  fin_cases doubled
  · simpa using append_corner (edge_squared u v' hu hv nc sep) avg
  · have avg' : Projects W ((t+c)/2) := by simpa only [add_comm t c] using avg
    simpa [mul_comm (V^2) U] using append_corner (edge_squared v' u hv hu nt sep.symm) avg'
  · obtain ⟨p,q⟩ := corner_squared u v' (inverse_projects avg) hu hv sep
    have E : U*V=(U*V*W^2)*(W⁻¹)^2 := by group
    simpa using And.intro
      (show U*V*W^2≠1 from fun eq => p (by simpa [eq] using E))
      (show U*V*W^2≠ -1 from fun eq => q (by simpa [eq] using E))

/-- The signed 1, 1, 2 exponents on the projected physical columns. -/
theorem projected_signed_edge_edge_progression {z : Fin 4 → ℂˣ} {a b : ℚ}
    (P : ∀ j, Projects (z j) (![a,b,a+b,a-b] j))
    (H : ∀ j, RationalHalf (z j:ℂ))
    (nz : ∀ j : Fin 4, (![a,b,a+b,a-b] j)≠0)
    (other : Bool) (doubled : Fin 3) (su sv sw : Bool) :
    (∏ j, z j ^ edgeEdgeProgressionExponents other doubled su sv sw j) ≠ 1 ∧
    (∏ j, z j ^ edgeEdgeProgressionExponents other doubled su sv sw j) ≠ -1 := by
  let f (j : Fin 4) (s : Bool) := if s then z j else (z j)⁻¹
  have good (j : Fin 4) (s : Bool) : Projects (f j s) (![a,b,a+b,a-b] j) := by
    cases s <;> first | exact P j | exact inverse_projects (P j)
  have half (j : Fin 4) (s : Bool) : RationalHalf (f j s:ℂ) := by
    cases s
    · simpa [f] using (H j).inv
    · exact H j
  have ex (j : Fin 4) (i : Fin 3) (s : Bool) :
      z j ^ edgeEdgeProgressionCoeff doubled i s=f j s ^ (if doubled=i then (2:ℕ) else 1) := by
    have orient : z j ^ signInt s = f j s := by cases s <;> simp [f,signInt]
    rw [edgeEdgeProgressionCoeff,zpow_mul,orient]
    by_cases D : doubled=i
    · simpa only [if_pos D] using (zpow_natCast (f j s) 2)
    · simp [D]
  have sep : |a+b|≠|a-b| := by
    intro E
    rcases abs_eq_abs.mp E with E|E
    · exact nz 1 (by change b=0; linarith only [E])
    · exact nz 0 (by change a=0; linarith only [E])
  cases other
  · have avg : Projects (f 0 sw) ((a+b+(if false then -(a-b) else a-b))/2) := by
      rw [show (a+b+(if false then -(a-b) else a-b))/2=a by simp]
      exact good 0 sw
    have X := projected_edge_edge_progression false (good 2 su) (good 3 sv) avg
      (half 2 su) (half 3 sv) (nz 2) (nz 3) sep doubled
    simpa [Fin.prod_univ_four,edgeEdgeProgressionExponents,ex,mul_comm,mul_left_comm,mul_assoc]
      using X
  · have avg : Projects (f 1 sw) ((a+b+(if true then -(a-b) else a-b))/2) := by
      rw [show (a+b+(if true then -(a-b) else a-b))/2=b by simp; ring]
      exact good 1 sw
    have X := projected_edge_edge_progression true (good 2 su) (good 3 sv) avg
      (half 2 su) (half 3 sv) (nz 2) (nz 3) sep doubled
    simpa [Fin.prod_univ_four,edgeEdgeProgressionExponents,ex,mul_comm,mul_left_comm,mul_assoc]
      using X

/-- A word of Gaussian norm equal to the center has a rational half
angle given by the word divided by the center root. -/
theorem word_rationalHalf {e : ℕ} {w : GaussianInt} (he : 0<e)
    (hn : w.norm.natAbs=e^2) : RationalHalf (gaussPhase w) := by
  have eqn : w.norm=(e:ℤ)^2 := by
    simpa only [GaussianInt.abs_natCast_norm,Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℤ)) hn
  change w.re*w.re-(-1)*w.im*w.im=(e:ℤ)^2 at eqn
  have n : (w.re:ℚ)^2+(w.im:ℚ)^2=(e:ℚ)^2 := by
    exact_mod_cast (show w.re^2+w.im^2=(e:ℤ)^2 by linear_combination eqn)
  have en : (e:ℚ)≠0 := by exact_mod_cast he.ne'
  refine ⟨(w.re:ℚ)/e,(w.im:ℚ)/e,?_,?_⟩
  · rw [div_pow,div_pow,←add_div,n,div_self (pow_ne_zero 2 en)]
  · rw [gaussPhase_eq_normalized_square he hn]
    congr 1
    rw [GaussianInt.toComplex_def,phase]
    push_cast
    ring

/-- The actual Gaussian words of a physical board admit no such signed
character. Both relative edge orders are covered by the doubled position
and the two independent edge signs. -/
theorem grid_word_edge_edge_progression {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2) (w : Fin 4 → GaussianInt)
    (norm : ∀ j, (w j).norm.natAbs=e^2) (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (other : Bool) (doubled : Fin 3) (su sv sw : Bool) :
    (∏ j, gaussPhase (w j)^edgeEdgeProgressionExponents other doubled su sv sw j) ≠ 1 ∧
    (∏ j, gaussPhase (w j)^edgeEdgeProgressionExponents other doubled su sv sw j) ≠ -1 := by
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
  have nd (j : Fin 4) : (![x,y,x+y,x-y] j)≠0 := by
    have N : directions a b j≠0 := by
      intro eq
      exact n j (abs_eq_zero.mp (by rw [fit,eq,abs_zero]))
    rw [←Q]
    exact div_ne_zero (by exact_mod_cast N) (by positivity)
  have P (j : Fin 4) : Projects (z j) (![x,y,x+y,x-y] j) := by
    have O : (w j*w j).im=offset (w j) := by simp [offset,pow_two]
    have B : Projects (z j) ((offset (w j):ℚ)/(e:ℚ)^2) := integer_phase_projects he (norm j) O
    rw [←Q]
    rcases abs_eq_abs.mp (fit j) with H|H
    · rwa [H] at B
    · have C := projects_neg_coordinate B
      simpa only [H,Int.cast_neg,neg_div,neg_neg] using C
  have H (j : Fin 4) : RationalHalf (z j:ℂ) := word_rationalHalf he (norm j)
  obtain ⟨p,q⟩ := projected_signed_edge_edge_progression P H nd other doubled su sv sw
  let v : ℂˣ := ∏ j, z j ^ edgeEdgeProgressionExponents other doubled su sv sw j
  have E : (v:ℂ)=∏ j, gaussPhase (w j)^edgeEdgeProgressionExponents other doubled su sv sw j := by
    simp [v,z,Units.coe_prod]
  rw [←E]
  change v≠1 at p
  change v≠ -1 at q
  exact ⟨fun h => p (Units.ext h),fun h => q (Units.ext h)⟩

#print axioms projected_edge_edge_progression
#print axioms projected_signed_edge_edge_progression
#print axioms word_rationalHalf
#print axioms grid_word_edge_edge_progression
end GlobalQuartet

namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet
open MagicSquareCenter.GaussianWords (weight)

/-- The normalized valuation matrix for the physical words has no signed
1, 1, 2 kernel vector on both edges and one corner. -/
theorem edge_edge_progression_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (other : Bool) (doubled : Fin 3) (su sv sw : Bool) :
    (fun j => (edgeEdgeProgressionExponents other doubled su sv sw j:ℚ)) ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro K
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have nz (i : e.primeFactors) : π i≠0 := (gaussian_prime_of_norm (hp i).1 (N i)).ne_zero
  exact (grid_word_edge_edge_progression he distinct _ (columnWords_norm he π idx N bound)
    fit other doubled su sv sw).1 (character_one_of_mem_ker π nz _ pos idx bound _ K)

#print axioms edge_edge_progression_not_in_kernel
end MagicSquareCenter.PhaseRelations
