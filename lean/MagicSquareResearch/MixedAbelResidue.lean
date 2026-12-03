import MagicSquareResearch.MixedChabautyDiskSeries
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Local residues of a normalized primitive against the logarithmic
differential of split zeros and poles in a seven-adic disk. -/
namespace MagicSquareCenter.MixedAbelResidue
open MixedChabautyDisk
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Q₇" => ℚ_[7]

/-- With the variable equal to the inverse disk coordinate, multiplying
this series by that variable expands the pole 1/(z-q). -/
def pole (q : Q₇) : Q₇⟦X⟧ := PowerSeries.mk (fun k => q^k)

theorem pole_inverse (q : Q₇) :
    (1-PowerSeries.C q*PowerSeries.X)*pole q=1 := by
  ext n
  cases n with
  | zero => simp [pole,sub_mul,mul_assoc]
  | succ n => simp [pole,sub_mul,mul_assoc,pow_succ,mul_comm q]

/-- Coefficient at z^(-k-1) of the signed sum of simple poles. -/
def moment (s : List (ℤ × Q₇)) (k : ℕ) : Q₇ :=
  (s.map (fun p => (p.1:Q₇)*p.2^k)).sum

def polarPart (s : List (ℤ × Q₇)) : Q₇⟦X⟧ :=
  (s.map (fun p => PowerSeries.C (p.1:Q₇)*pole p.2)).sum

theorem polar_coeff (s : List (ℤ × Q₇)) (k : ℕ) :
    PowerSeries.coeff k (polarPart s)=moment s k := by
  induction s with
  | nil => simp [polarPart,moment]
  | cons p s ih =>
    simp only [polarPart,moment,List.map_cons,List.sum_cons,map_add,PowerSeries.coeff_C_mul,
      pole,PowerSeries.coeff_mk] at *
    rw [ih]

private def remainder (c : ℕ → Q₇) (s : List (ℤ × Q₇)) (n : ℕ) : Q₇ :=
  c (n+1)*moment s (n+2)*((n+2:ℕ):Q₇)⁻¹

private theorem remainder_sum (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1) (s : List (ℤ × Q₇))
    (small : ∀ p ∈ s, ‖p.2‖≤(1:ℝ)/7) :
    HasSum (remainder c s)
      ((s.map (fun p => (p.1:Q₇)*(∑' n, tailTerm c p.2 n))).sum) := by
  induction s with
  | nil =>
    have e : remainder c []=fun _ => 0 := by funext n; simp [remainder,moment]
    rw [e]
    exact hasSum_zero
  | cons p s ih =>
    have hp := ((tail_summable hc (small p (List.mem_cons_self ..))).hasSum).mul_left (p.1:Q₇)
    have hs := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    have step : remainder c (p::s) =
        (fun n => (p.1:Q₇)*tailTerm c p.2 n + remainder c s n) := by
      funext n
      simp only [remainder,moment,List.map_cons,List.sum_cons,tailTerm]
      ring
    rw [step]
    exact hp.add hs

/-- Pair the positive coefficients of the primitive with the corresponding
negative Laurent coefficients of the logarithmic derivative. The sum
converges and equals the evaluations at the zeros minus those at the poles. -/
theorem primitive_residue (c : ℕ → Q₇) (hc : ∀ n, ‖c n‖≤1) (s : List (ℤ × Q₇))
    (small : ∀ p ∈ s, ‖p.2‖≤(1:ℝ)/7) :
    c 0*PowerSeries.coeff 1 (polarPart s) +
        (∑' n, c (n+1)*PowerSeries.coeff (n+2) (polarPart s)*((n+2:ℕ):Q₇)⁻¹) =
      (s.map (fun p => (p.1:Q₇)*primitive c p.2)).sum := by
  simp only [polar_coeff]
  change c 0*moment s 1 + (∑' n, remainder c s n) = _
  rw [(remainder_sum c hc s small).tsum_eq]
  clear small
  induction s with
  | nil => simp [moment]
  | cons p s ih =>
    simp only [moment,List.map_cons,List.sum_cons,pow_one] at *
    rw [mul_add,add_add_add_comm,ih]
    simp only [primitive]
    ring

#print axioms pole_inverse
#print axioms primitive_residue
end
end MagicSquareCenter.MixedAbelResidue
