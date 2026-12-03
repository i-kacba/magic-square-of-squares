import MagicSquareResearch.ThreePrimeResidualAuditCensus

/-! Completeness for the admissible weighted signatures before any marker move,
lower-row sign change or exchange of the two lower rows. Each column has
already been oriented by its nonzero p-index. -/
namespace ThreePrimeResidual.Audit

/-- Two ternary rows with a marked first-row column. The six inequality
tests use unordered column pairs. The four deletion tests use both signs
in at least one remaining row. -/
abbrev RawAdmissible (m : Fin 4) (x y : ℕ) : Prop :=
  rowShape x = true ∧ rowShape y = true ∧
  (∀ i j : Fin 4, i ≠ j → i ≠ m → j ≠ m →
    digit x i ≠ digit x j ∨ digit y i ≠ digit y j) ∧
  ∀ j : Fin 4, mixed x j = true ∨ mixed y j = true

private def swapAt (m : Fin 4) (x : ℕ) :=
  match m.val with | 1 => swapCorner x | 3 => swapEdge x | _ => x
private def normRow (m : Fin 4) (x : Fin 81) := orient (swapAt m x)
private def perm (m j : Fin 4) : Fin 4 :=
  match m.val with
  | 1 => ![1,0,2,3] j
  | 3 => ![0,1,3,2] j
  | _ => j
private def marked (m : Fin 4) : Fin 4 := if m < 2 then 0 else 2

private theorem indices : ∀ m : Fin 4,
    (perm m (marked m) = m) ∧ (∀ i j, perm m i = perm m j → i=j) ∧
    (marked m).val = 2*(m.val/2) := by decide +kernel

/- Row switches may reverse digit values, and preserve equality of two
digits, the balanced-column count and the two-sign test. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows : ∀ (m : Fin 4) (x : Fin 81),
    rowShape (normRow m x) = rowShape x ∧
    (∀ i : Fin 4, mixed (normRow m x) i = mixed x (perm m i)) ∧
    (∀ i j : Fin 4, (digit (normRow m x) i == digit (normRow m x) j) =
      (digit x (perm m i) == digit x (perm m j))) := by decide +kernel

private theorem move {m : Fin 4} {x y : Fin 81} (h : RawAdmissible m x y) :
    RawAdmissible (marked m) (normRow m x) (normRow m y) := by
  obtain ⟨rx,mx,dx⟩ := rows m x
  obtain ⟨ry,my,dy⟩ := rows m y
  obtain ⟨mark,inj,_⟩ := indices m
  refine ⟨rx.trans h.1,ry.trans h.2.1,?_,?_⟩
  · intro i j ij im jm
    have away (v : Fin 4) (hv : v ≠ marked m) : perm m v ≠ m :=
      fun z => hv (inj _ _ (z.trans mark.symm))
    rcases h.2.2.1 _ _ (fun z => ij (inj _ _ z)) (away _ im) (away _ jm) with H|H
    · left; intro H'
      have e := dx i j
      simp [H',H] at e
    · right; intro H'
      have e := dy i j
      simp [H',H] at e
  · intro j
    rw [mx,my]
    exact h.2.2.2 _

private theorem sortRows {m : Fin 4} {x y : ℕ} (h : RawAdmissible m x y) :
    RawAdmissible m (min x y) (max x y) := by
  rcases le_total x y with xy|yx
  · simpa only [min_eq_left xy,max_eq_right xy] using h
  · simp only [min_eq_right yx,max_eq_left yx]
    exact ⟨h.2.1,h.1,fun i j a b c => (h.2.2.1 i j a b c).symm,fun j => (h.2.2.2 j).symm⟩

private theorem packed {m : Fin 4} {x y : ℕ} (h : RawAdmissible m x y) :
    admissible m x y = true := by
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨⟨⟨h.1,h.2.1⟩,?_⟩,?_⟩
  · intro i hi j hj
    by_cases im : i=m.val
    · simp [im]
    by_cases jm : j=m.val
    · simp [jm]
    have K := h.2.2.1 ⟨i,hi⟩ ⟨j,by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega)
      (by intro e; exact im (congrArg Fin.val e)) (by intro e; exact jm (congrArg Fin.val e))
    change digit x i ≠ digit x j ∨ digit y i ≠ digit y j at K
    rcases K with k|k <;> simp [k]
  · intro j hj
    simpa using h.2.2.2 ⟨j,hj⟩

def rawKey (m : Fin 4) (x y : Fin 81) :=
  let xy := initialRows m x y
  orbitCode (m.val / 2) xy.1 xy.2

theorem raw_mem {m : Fin 4} {x y : Fin 81} (h : RawAdmissible m x y) :
    rawKey m x y ∈ codes := by
  apply (normalized_census m x y).mp
  have H := packed (sortRows (move h))
  rw [(indices m).2.2] at H
  fin_cases m <;> exact H

private def decodeMarker (k : ℕ) : Fin 4 := ⟨2*(k/1681)%4,by omega⟩
private def decodeFirst (k : ℕ) : Fin 81 := ⟨k/41%41,by omega⟩
private def decodeSecond (k : ℕ) : Fin 81 := ⟨k%41,by omega⟩

private def represented (k : ℕ) : Bool :=
  let m := decodeMarker k
  let x := decodeFirst k
  let y := decodeSecond k
  decide (RawAdmissible m x y ∧ rawKey m x y = k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_represented : codes.all represented = true := by decide +kernel

/-- The actual image of the raw admissible ternary rows, with all four
marker positions, is exactly the 134-element list. -/
theorem catalogue_iff_represented (k : ℕ) :
    k ∈ codes ↔ ∃ (m : Fin 4) (x y : Fin 81), RawAdmissible m x y ∧ rawKey m x y = k := by
  constructor
  · intro h
    exact ⟨decodeMarker k,decodeFirst k,decodeSecond k,
      of_decide_eq_true (List.all_eq_true.mp all_represented k h)⟩
  · rintro ⟨m,x,y,h,rfl⟩
    exact raw_mem h

#print axioms catalogue_iff_represented
end ThreePrimeResidual.Audit
