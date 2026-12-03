import MagicSquareResearch.MixedAbelCenteredFunction
import MagicSquareResearch.MixedAbelFinitePole

/-! The Cauchy residue of a finite rational logarithm with a single disk pole. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelBoundary MixedAbelDiskPole
open Polynomial hiding factor
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F := ((algebraMap Disk F).comp rationalScalar).toAlgebra

def positiveCoefficients (c : ℕ → K) (i : ℤ) : K := if 0 ≤ i then c i.toNat else 0

def poleCoefficients (q : K) (d : ℕ) (k : ℤ) : K :=
  if k ≤ -((d:ℤ)+1) then (outerPole q d).coeff (-k-(d:ℤ)-1).toNat else 0

theorem convolution_residue (c : ℕ → K) (q : K) (d : ℕ) :
    convolution (positiveCoefficients c) (poleCoefficients q d) (-1)=outerResidue c q d := by
  let j (n : ℕ) : ℤ := (d:ℤ)+n
  have inj : Function.Injective j := by intro n m h; dsimp [j] at h; omega
  let term (i : ℤ) := positiveCoefficients c i*poleCoefficients q d (-1-i)
  have sup : Function.support term ⊆ Set.range j := by
    intro i hi
    have low : (d:ℤ) ≤ i := by
      by_contra! h
      have off : ¬ -1-i ≤ -((d:ℤ)+1) := by omega
      exact hi (by simp only [term,poleCoefficients,if_neg off,mul_zero])
    exact ⟨(i-d).toNat,by dsimp [j]; omega⟩
  change (∑' i : ℤ,term i)=_
  rw [←inj.tsum_eq sup]
  unfold outerResidue
  apply tsum_congr
  intro n
  have pos : 0≤j n := by dsimp [j]; omega
  have neg : -1-j n ≤ -((d:ℤ)+1) := by dsimp [j]; omega
  simp only [term,positiveCoefficients,poleCoefficients,if_pos pos,if_pos neg]
  rw [show (j n).toNat=d+n by dsimp [j]; omega,
    show (-(-1-j n)-(d:ℤ)-1).toNat=n by dsimp [j]; omega]

theorem residue_pairing (c : ℕ → K) (L : LaurentCoefficients) :
    convolution (positiveCoefficients c) L (-1)=∑' n : ℕ,c n*L (-((n:ℤ)+1)) := by
  let term (i : ℤ) := positiveCoefficients c i*L (-1-i)
  have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := Nat.cast_injective
  have sup : Function.support term ⊆ Set.range (fun n : ℕ => (n:ℤ)) := by
    intro i hi
    have h : 0 ≤ i := by by_contra! neg; exact hi (by simp [term,positiveCoefficients,neg.not_ge])
    exact ⟨i.toNat,Int.toNat_of_nonneg h⟩
  change (∑' i : ℤ,term i)=_
  rw [←inj.tsum_eq sup]
  apply tsum_congr
  intro n
  simp [term,positiveCoefficients,show (-1:ℤ)-n= -((n:ℤ)+1) by omega]

/-- At every truncation order, the coefficient of degree -1 of the outer
expansion of the rational differential is its residue in the local field. -/
theorem finite_log_disk_residue (u : Diskˣ) (q : O) (hq : ‖q‖<1) (m : ℤ) (f : F)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m)) :
    ∃ (a : O) (ha : ‖a‖<1), (a=0 ∨ a=q) ∧ ∀ (N : ℕ) (W : Disk), ∃ b : Disk,
      aeval (f-1) (logPartial N)*frac W=frac b/(frac (factor a))^(m.natAbs*N+1) ∧
      (localExpansion a ha (aeval (f-1) (logPartial N)*frac W)).coeff (-1)=
        convolution (positiveCoefficients (fun n => (regularSeries b).coeff n))
          (poleCoefficients a (m.natAbs*N)) (-1) := by
  obtain ⟨a,where_,poles⟩ := finite_log_one_pole u q m f fac
  have ha : ‖a‖<1 := by rcases where_ with rfl|rfl; simp; exact hq
  refine ⟨a,ha,where_,?_⟩
  intro N W
  obtain ⟨b,hb⟩ := poles N W
  exact ⟨b,hb,(localExpansion_residue a ha _ b _ hb).trans (convolution_residue _ _ _).symm⟩

#print axioms finite_log_disk_residue
#print axioms residue_pairing
end
end MagicSquareCenter.MixedAbelPolar
