import MagicSquareResearch.ThreePrimeBinaryDeletions

/-! The 1:2:3:4 profile has six physical pair assignments. -/
namespace MagicSquareCenter.SquarefreeDenseBlocks

open ThreePrimeResidual ThreePrimeResidual.Physical ThreePrimeResidual.Physical.Binary

/-- Columns in ascending coefficient order. Rows are represented up to sign. -/
def pattern : Matrix3 := ![![2,2,2],![0,1,2],![0,2,0],![2,0,1]]

/-- The named class and row switch indexed by the unordered corner pair. -/
def pairCertificate (i j : Fin 4) : Fin 28 × Fin 24 :=
  match (min i.val j.val,max i.val j.val) with
  | (0,1) => (25,2)
  | (0,2) => (26,5)
  | (0,3) => (23,5)
  | (1,2) => (21,0)
  | (1,3) => (19,0)
  | _ => (22,5)

private def pairMatches (p q : Vector) (n : Fin 28) (h : Fin 24) (r s : Fin 4) : Prop :=
  (index p=index (named n h r) ∧ index q=index (named n h s)) ∨
  (index p=index (named n h s) ∧ index q=index (named n h r))

private instance (p q n h r s) : Decidable (pairMatches p q n h r s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The table checks all 24 assignments, preserving the roles of the pairs. -/
theorem covers_permutations : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    let cert := pairCertificate i j
    18≤cert.1.val ∧ pairMatches (pattern i) (pattern j) cert.1 cert.2 0 1 ∧
      pairMatches (pattern k) (pattern l) cert.1 cert.2 2 3 := by
  decide +kernel

private theorem abs_projective (A : Fin 3 → G) (v : Vector) :
    |offset (value A (unpack (index v)))|=|offset (value A v)| := by
  rcases projection v with h|h <;> rw [h]
  rw [flip_value]
  simp [offset,←star_pow,Zsqrtd.im_star]

private theorem inverse_perm : ∀ (p : Fin 6) (i : Fin 3), inverseRow p (rowPerm p i)=i := by
  decide

private theorem switch_word (n : Fin 28) (A : Fin 3 → G) (j : Fin 4) (h : Fin 24) :
    value A (named n h j)=namedWord n (reorder A h) j := by
  let p : Fin 6 := ⟨h.val/4,by omega⟩
  let s : Fin 4 := ⟨h.val%4,by omega⟩
  let f (i : Fin 3) := part (reorder A h i) (namedDigit n j i)
  have sw (a : G) (b : Bool) (d : Digit) :
      part a (if b then d else complement d)=part (side b a) d := by
    cases b <;> fin_cases d <;> simp [part,complement,side,star_star,mul_comm]
  have atRow (i : Fin 3) : part (A i) (named n h j i)=f (rowPerm p i) := by
    change part (A i) (if axis s i then namedDigit n j (rowPerm p i) else complement (namedDigit n j (rowPerm p i)))=
      part (side (axis s (inverseRow p (rowPerm p i))) (A (inverseRow p (rowPerm p i)))) _
    rw [sw,inverse_perm]
  have prod (q : Fin 6) : f (rowPerm q 0)*f (rowPerm q 1)*f (rowPerm q 2)=f 0*f 1*f 2 := by
    fin_cases q
    · rfl
    · change f 0*f 2*f 1 = _; ac_rfl
    · change f 1*f 0*f 2 = _; ac_rfl
    · change f 1*f 2*f 0 = _; ac_rfl
    · change f 2*f 0*f 1 = _; ac_rfl
    · change f 2*f 1*f 0 = _; ac_rfl
  change part (A 0) _ * part (A 1) _ * part (A 2) _=f 0*f 1*f 2
  rw [atRow,atRow,atRow]
  exact prod p

/-- Every permutation of the grouped profile is excluded for composite blocks. -/
theorem pattern_excluded {A : Fin 3 → G} (B : Blocks A) (σ : Equiv.Perm (Fin 4))
    {x y : ℤ} (fit : ∀ j, |offset (value A (pattern (σ j)))|=|MagicSquareCenter.directions x y j|) :
    False := by
  obtain ⟨high,L,R⟩ := covers_permutations (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  let cert := pairCertificate (σ 0) (σ 1)
  let A' := reorder A cert.2
  have transfer {i j : Fin 4} (eq : index (pattern (σ i))=index (named cert.1 cert.2 j)) :
      |offset (namedWord cert.1 A' j)|=|MagicSquareCenter.directions x y i| := by
    rw [←switch_word cert.1 A j cert.2,←abs_projective A (named cert.1 cert.2 j),←eq,abs_projective]
    exact fit i
  have F : Fits (namedWord cert.1 A') x y := by
    constructor
    · rcases L with ⟨u,v⟩|⟨u,v⟩
      · exact Or.inl ⟨transfer u,transfer v⟩
      · exact Or.inr ⟨transfer v,transfer u⟩
    · rcases R with ⟨u,v⟩|⟨u,v⟩
      · exact Or.inl ⟨transfer u,transfer v⟩
      · exact Or.inr ⟨transfer v,transfer u⟩
  exact ten_excluded cert.1 high (reordered_blocks B cert.2) (MagicNumbers.layout_of_fits F)

#print axioms covers_permutations
#print axioms pattern_excluded
end MagicSquareCenter.SquarefreeDenseBlocks
