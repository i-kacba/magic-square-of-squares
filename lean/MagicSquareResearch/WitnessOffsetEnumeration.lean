import MagicSquareResearch.WitnessGaussian

/-!
# Completeness of Gaussian offset enumeration at a factored center
-/

namespace MagicSquares.Witness

local notation "ℤ[i]" => GaussianInt

/-- One block gives a Gaussian prime and the exponent of its rational
prime in the norm being enumerated. -/
abbrev NormBlock := ℤ[i] × ℕ

def blockNorm (blocks : List NormBlock) : ℕ :=
  (blocks.map fun (π, n) => π.norm.natAbs ^ n).prod

def splitBlocks : List NormBlock → Prop
  | [] => True
  | (π, _) :: rest =>
      π.norm.natAbs.Prime ∧ ¬ π.norm.natAbs ∣ blockNorm rest ∧ splitBlocks rest

def gaussianProducts : List NormBlock → List ℤ[i]
  | [] => [1]
  | (π, n) :: rest => (List.range (n + 1)).flatMap fun i =>
      (gaussianProducts rest).map fun w => π ^ i * (star π) ^ (n - i) * w

private theorem mem_products_of_norm {z : ℤ[i]} {blocks : List NormBlock}
    (hs : splitBlocks blocks) (hz : z.norm.natAbs = blockNorm blocks) :
    ∃ w ∈ gaussianProducts blocks, ∃ u : ℤ[i],
      u.norm.natAbs = 1 ∧ z = w * u := by
  induction blocks generalizing z with
  | nil =>
      exact ⟨1, by simp [gaussianProducts], z, hz, (one_mul z).symm⟩
  | cons block rest ih =>
      obtain ⟨π, n⟩ := block
      obtain ⟨hp, hpc, hsrest⟩ := hs
      obtain ⟨i, hi, y, hny, hy⟩ := gaussian_prime_block hp rfl hpc hz
      obtain ⟨w, hw, u, hu, heq⟩ := ih hsrest hny
      refine ⟨π ^ i * (star π) ^ (n - i) * w, ?_, u, hu, ?_⟩
      · simp only [gaussianProducts, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨i, by omega, w, hw, rfl⟩
      · rw [hy, heq]
        ac_rfl

private theorem offset_has_gaussian_square {e u v : ℕ} {d : ℤ}
    (hu : (u : ℤ) ^ 2 = (e : ℤ) ^ 2 + d)
    (hv : (v : ℤ) ^ 2 = (e : ℤ) ^ 2 - d) :
    ∃ z : ℤ[i], (z * z).im = d ∧ z.norm.natAbs = e ^ 2 := by
  have parity (n : ℤ) : n ^ 2 % 2 = n % 2 := by
    rw [pow_two, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hsum : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = 2 * (e : ℤ) ^ 2 := by rw [hu, hv]; ring
  have hpar : (u : ℤ) % 2 = (v : ℤ) % 2 := by
    have h₁ := parity (u : ℤ)
    have h₂ := parity (v : ℤ)
    omega
  let x : ℤ := ((u : ℤ) + (v : ℤ)) / 2
  let y : ℤ := ((u : ℤ) - (v : ℤ)) / 2
  have hux : x + y = (u : ℤ) := by dsimp [x, y]; omega
  have hvx : x - y = (v : ℤ) := by dsimp [x, y]; omega
  rw [← hux] at hu
  rw [← hvx] at hv
  let z : ℤ[i] := ⟨x, y⟩
  refine ⟨z, ?_, ?_⟩
  · change x * y + y * x = d
    nlinarith only [hu, hv]
  · have hn : z.norm = (e : ℤ) ^ 2 := by
      change x * x - (-1) * y * y = _
      nlinarith only [hu, hv]
    rw [hn]
    simp

private theorem unit_norm_square {u : ℤ[i]} (h : u.norm.natAbs = 1) :
    u * u = 1 ∨ u * u = -1 := by
  have hnorm := congrArg (fun n : ℕ => (n : ℤ)) h
  rw [GaussianInt.abs_natCast_norm] at hnorm
  obtain ⟨a, b⟩ := u
  change a * a - (-1) * b * b = 1 at hnorm
  have ha : |a| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg b])
  have hb : |b| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg a])
  rcases Int.abs_le_one_iff.mp ha with rfl | rfl | rfl <;>
    rcases Int.abs_le_one_iff.mp hb with rfl | rfl | rfl <;>
    norm_num at hnorm <;>
    decide

/-- An offset given by two opposite squares is the absolute imaginary
coordinate of the square of a product in the finite enumeration. -/
theorem offset_mem_gaussian_products {blocks : List NormBlock} {e u v : ℕ} {d : ℤ}
    (hs : splitBlocks blocks) (he : blockNorm blocks = e ^ 2)
    (hu : (u : ℤ) ^ 2 = (e : ℤ) ^ 2 + d)
    (hv : (v : ℤ) ^ 2 = (e : ℤ) ^ 2 - d) :
    ∃ w ∈ gaussianProducts blocks, (w * w).im.natAbs = d.natAbs := by
  obtain ⟨z, him, hn⟩ := offset_has_gaussian_square hu hv
  obtain ⟨w, hw, t, ht, heq⟩ := mem_products_of_norm hs (hn.trans he.symm)
  have hsq : z * z = (w * w) * (t * t) := by rw [heq]; ac_rfl
  refine ⟨w, hw, ?_⟩
  rcases unit_norm_square ht with h | h
  · rw [hsq, h, mul_one] at him
    rw [him]
  · rw [hsq, h, mul_neg_one, Zsqrtd.im_neg] at him
    rw [← him, Int.natAbs_neg]

/-- The two values at distance `d` from the square center are squares. -/
def IsOppositeOffset (e d : ℕ) : Prop :=
  ∃ u v : ℕ, (u : ℤ) ^ 2 = (e : ℤ) ^ 2 + d ∧ (v : ℤ) ^ 2 = (e : ℤ) ^ 2 - d

def NormalizedQuartet (e : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≠ 2 * a ∧ IsOppositeOffset e a ∧
    IsOppositeOffset e b ∧ IsOppositeOffset e (a + b) ∧ IsOppositeOffset e (b - a)

def offsetCandidates (blocks : List NormBlock) : List ℕ :=
  ((gaussianProducts blocks).map fun w => (w * w).im.natAbs).eraseDups

def hasQuartet (ds : List ℕ) : Bool :=
  ds.any fun a => ds.any fun b =>
    decide (0 < a) && decide (a < b) && decide (b ≠ 2 * a) &&
      ds.contains (a + b) && ds.contains (b - a)

theorem offset_mem_candidates {blocks : List NormBlock} {e d : ℕ}
    (hs : splitBlocks blocks) (he : blockNorm blocks = e ^ 2)
    (h : IsOppositeOffset e d) : d ∈ offsetCandidates blocks := by
  obtain ⟨u, v, hu, hv⟩ := h
  obtain ⟨w, hw, heq⟩ := offset_mem_gaussian_products hs he hu hv
  simp only [offsetCandidates, List.mem_eraseDups, List.mem_map]
  exact ⟨w, hw, by simpa using heq⟩

theorem no_quartet_of_complete_scan {blocks : List NormBlock} {e : ℕ}
    (hs : splitBlocks blocks) (he : blockNorm blocks = e ^ 2)
    (hscan : hasQuartet (offsetCandidates blocks) = false) :
    ¬ NormalizedQuartet e := by
  have mem_offset {d : ℕ} (h : IsOppositeOffset e d) : d ∈ offsetCandidates blocks :=
    offset_mem_candidates hs he h
  rintro ⟨a, b, ha, hab, hna, h₁, h₂, h₃, h₄⟩
  have found : hasQuartet (offsetCandidates blocks) = true := by
    simp only [hasQuartet, List.any_eq_true]
    refine ⟨a, mem_offset h₁, b, mem_offset h₂, ?_⟩
    simp [ha, hab, hna, mem_offset h₃, mem_offset h₄]
  rw [hscan] at found
  contradiction

#print axioms offset_mem_gaussian_products
#print axioms no_quartet_of_complete_scan

end MagicSquares.Witness
