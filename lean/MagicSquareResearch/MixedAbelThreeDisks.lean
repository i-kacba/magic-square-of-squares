import MagicSquareResearch.MixedAbelAnchor
import MagicSquareResearch.MixedAbelLaurent

/-! The three signed pairs in the divisor of the principal multiple. -/
namespace MagicSquareCenter.MixedAbelRelation
open MixedCantorLog MixedCantorGeometry MixedAbelKernel MixedChabautyDisk MixedAbelBoundary
open Filter Topology
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

def combination (a b : O) (U V : O⟦X⟧) := PowerSeries.C a*U+PowerSeries.C b*V

private theorem combination_coeff (a b : O) (U V : O⟦X⟧) (n : ℕ) :
    coefficients (combination a b U V) n=(a:K)*coefficients U n+(b:K)*coefficients V n := by
  simp only [combination,coefficients,map_add,PowerSeries.coeff_C_mul,PadicInt.coe_add,PadicInt.coe_mul]

theorem primitive_combination (a b : O) (U V : O⟦X⟧) {q : K} (small : ‖q‖≤(1:ℝ)/7) :
    primitive (coefficients (combination a b U V)) q =
      (a:K)*primitive (coefficients U) q+(b:K)*primitive (coefficients V) q := by
  have add (n : ℕ) : tailTerm (coefficients (combination a b U V)) q n =
      (a:K)*tailTerm (coefficients U) q n+(b:K)*tailTerm (coefficients V) q n := by
    simp only [tailTerm,combination_coeff]
    ring
  have sum (F : O⟦X⟧) := tail_summable (c:=coefficients F) (fun i => (F.coeff i).property) small
  have H := ((sum U).hasSum.mul_left (a:K)).add ((sum V).hasSum.mul_left (b:K))
  have T : (∑' n,tailTerm (coefficients (combination a b U V)) q n)=
      (a:K)*(∑' n,tailTerm (coefficients U) q n)+(b:K)*(∑' n,tailTerm (coefficients V) q n) := by
    rw [show tailTerm (coefficients (combination a b U V)) q=
      (fun n => (a:K)*tailTerm (coefficients U) q n+(b:K)*tailTerm (coefficients V) q n) from funext add]
    exact H.tsum_eq
  simp only [primitive,combination_coeff,T]
  ring

def pairPrimitive (W : O⟦X⟧) (m : ℤ) (q : K) : K :=
  (([(m,q),(-m,0)] : List (ℤ × K)).map
    (fun p => (p.1:K)*primitive (coefficients W) p.2)).sum

theorem pairPrimitive_eq (W : O⟦X⟧) (m : ℤ) (q : K) :
    pairPrimitive W m q=(m:K)*primitive (coefficients W) q := by
  have zero : primitive (coefficients W) 0=0 := by simp [primitive,tailTerm]
  simp [pairPrimitive,zero]

structure DiskLogExpansion (W : O⟦X⟧) (m : ℤ) (q : K) where
  multiplier : LaurentCoefficients
  logDerivative : LaurentCoefficients
  radius : ℝ
  bound : ℝ
  radius_pos : 0<radius
  radius_lt_one : radius<1
  bound_nonneg : 0≤bound
  tail : Tendsto (fun i => ‖multiplier i‖*radius^i) cofinite (𝓝 0)
  small : gaussBound multiplier radius (1/2)
  bounded : gaussBound logDerivative radius bound
  polar : ∀ n : ℕ, logDerivative (-((n:ℤ)+2))=MixedAbelResidue.moment [(m,q),(-m,0)] (n+1)
  logCoefficients : ℕ → ℕ → K
  derivative : ∀ j n : ℕ, -((n+1:ℕ):K)*logCoefficients j n =
    logDerivative (-((n:ℤ)+2))-iterated multiplier logDerivative j (-((n:ℤ)+2))

def DiskLogExpansion.residue {W m q} (D : DiskLogExpansion W m q) (j : ℕ) : K :=
  ∑' n, coefficients W n*D.logCoefficients j n

theorem DiskLogExpansion.limit {W m q} (D : DiskLogExpansion W m q) (small : ‖q‖≤(1:ℝ)/7) :
    Tendsto D.residue atTop (𝓝 (-((m:K)*primitive (coefficients W) q))) := by
  rw [←pairPrimitive_eq]
  apply finite_log_residue_limit D.radius_pos D.radius_lt_one D.bound_nonneg D.tail D.small D.bounded
    (coefficients W) (fun i => (W.coeff i).property) [(m,q),(-m,0)] _ D.polar _ D.derivative
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact small
  · simp

def ordParameter (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) : K :=
  ((Q.xOrd-P.xOrd : O):K)

def ramParameter (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) : K :=
  (((Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c) : O):K)

theorem parameter_bounds (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    ‖ordParameter P Q‖≤(1:ℝ)/7 ∧ ‖ramParameter P Q‖≤(1:ℝ)/7 := by
  obtain ⟨o,b,ho,hb,_,_⟩ := local_changes P Q
  have H (z : O) : ‖((7*z : O):K)‖≤(1:ℝ)/7 := by
    rw [←PadicInt.norm_def,norm_mul,show ‖(7:O)‖=(1:ℝ)/7 from by simpa [one_div] using PadicInt.norm_p (p:=7)]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  exact ⟨by simpa only [ordParameter,ho] using H o,by simpa only [ramParameter,hb] using H b⟩

/-- At every truncation order, the three residues are those of a single
rational differential. Their vanishing sum implies the exact period equality. -/
theorem period_of_three_disks (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (a b : O) (W : O⟦X⟧) (m n : ℤ) (q : K) (small : ‖q‖≤(1:ℝ)/7)
    (target : DiskLogExpansion W m q)
    (ordinary : DiskLogExpansion (combination a b (ordForm (seriesAt (seedCenter P)) 0)
      (ordForm (seriesAt (seedCenter P)) 1)) (-n) (ordParameter P Q))
    (ramified : DiskLogExpansion (combination a b (branchForm (seriesAt (seedCenter P)) 0)
      (branchForm (seriesAt (seedCenter P)) 1)) (-n) (ramParameter P Q))
    (global : ∀ j, target.residue j+ordinary.residue j+ramified.residue j=0) :
    (m:K)*primitive (coefficients W) q=(n:K)*((a:K)*anchorIntegral P Q 0+(b:K)*anchorIntegral P Q 1) := by
  obtain ⟨so,sr⟩ := parameter_bounds P Q
  have lim := ((target.limit small).add (ordinary.limit so)).add (ramified.limit sr)
  have zero := tendsto_nhds_unique lim (show Tendsto
    (fun j => target.residue j+ordinary.residue j+ramified.residue j) atTop (𝓝 0) by
      simpa only [global] using (tendsto_const_nhds (f:=atTop) (x:=(0:K))))
  rw [primitive_combination a b _ _ so,primitive_combination a b _ _ sr,Int.cast_neg] at zero
  dsimp only [ordParameter,ramParameter] at zero
  dsimp only [anchorIntegral]
  linear_combination -zero

/-- For each principal multiple, it suffices to realize the three disk
expansions by residues summing to zero at every finite logarithm order. -/
theorem disk_uniqueness_of_three_disks
    (expansions : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (z : Bool) (a b : O) (t W : O⟦X⟧), differential z a b t W →
      ∀ (x w : ℚ) (h : w^2=x*MixedPairHalf.D x), inDisk z x →
      ∀ (m n : ℤ) (f : (FractionRing Affine)ˣ),
      anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m →
      ∃ (target : DiskLogExpansion W m (parameter z x w))
        (ordinary : DiskLogExpansion (combination a b (ordForm (seriesAt (seedCenter P)) 0)
          (ordForm (seriesAt (seedCenter P)) 1)) (-n) (ordParameter P Q))
        (ramified : DiskLogExpansion (combination a b (branchForm (seriesAt (seedCenter P)) 0)
          (branchForm (seriesAt (seedCenter P)) 1)) (-n) (ramParameter P Q)),
        ∀ j, target.residue j+ordinary.residue j+ramified.residue j=0) :
    MixedGenusTwo.DiskUniqueness := by
  apply disk_uniqueness_of_reciprocity
  intro P Q z a b t W form x w h hx m n f rel
  obtain ⟨target,ordinary,ramified,total⟩ := expansions P Q z a b t W form x w h hx m n f rel
  have bound : ‖parameter z x w‖≤(1:ℝ)/7 := by
    cases z with
    | false => exact (infinity_parameter h hx).1
    | true => exact (affine_parameter h hx).1
  exact period_of_three_disks P Q a b W m n _ bound target ordinary ramified total

#print axioms disk_uniqueness_of_three_disks
#print axioms primitive_combination
#print axioms period_of_three_disks
end
end MagicSquareCenter.MixedAbelRelation
