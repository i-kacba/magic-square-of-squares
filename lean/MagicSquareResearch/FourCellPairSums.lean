import MagicSquareResearch.FourCellSquareRatios

/-! Pair sums of original entries coincide exactly when their two lattice coordinates coincide. -/
namespace MagicSquareCenter.FourCell

abbrev Cell := Fin 3 × Fin 3
abbrev SumIndex := Fin 5 × Fin 5

private def coord : Fin 3 → Fin 3 → Cell :=
  ![![(2,1),(0,0),(1,2)],![(0,2),(1,1),(2,0)],![(1,0),(2,2),(0,1)]]

private def addCoord (x y : Fin 3) : Fin 5 := ⟨x.val+y.val,by omega⟩

def pairIndex (p : Cell × Cell) : SumIndex :=
  let u := coord p.1.1 p.1.2
  let v := coord p.2.1 p.2.2
  (addCoord u.1 v.1,addCoord u.2 v.2)

private def sumValue (m a b : ℤ) (i : SumIndex) :=
  2*m+((i.1:ℤ)-2)*a+((i.2:ℤ)-2)*b

private theorem grid_coord (m a b : ℤ) (i j : Fin 3) :
    grid m a b i j=m+(((coord i j).1:ℤ)-1)*a+(((coord i j).2:ℤ)-1)*b := by
  fin_cases i <;> fin_cases j <;> norm_num [grid,coord] <;> ring

def pairSum (g : Fin 3 → Fin 3 → ℤ) (p : Cell × Cell) : ℤ :=
  g p.1.1 p.1.2+g p.2.1 p.2.2

private theorem pairSum_eq (m a b : ℤ) (p : Cell × Cell) :
    pairSum (grid m a b) p=sumValue m a b (pairIndex p) := by
  unfold pairSum
  rw [grid_coord,grid_coord]
  simp [sumValue,pairIndex,addCoord]
  ring

private theorem short_ratio {a b u v : ℤ} (hb : 0<b) (le : b≤a) (no : ¬ Listed 2 a b)
    (hu : 0<u) (ub : u≤4) (hv : 0<v) (vb : v≤4) : u*a≠v*b := by
  unfold Listed at no
  interval_cases u <;> interval_cases v <;> omega

private theorem sumValue_injective {m a b : ℤ} (no : ¬ Listed 2 (max |a| |b|) (min |a| |b|))
    (ha : a≠0) (hb : b≠0) : Function.Injective (sumValue m a b) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  let u : ℤ := (i:ℤ)-k
  let v : ℤ := (l:ℤ)-j
  have rel : u*a=v*b := by
    dsimp [sumValue] at eq
    dsimp [u,v]
    linear_combination eq
  suffices z : u=0 by
    have z' : v=0 := by simpa [z,hb] using rel.symm
    have ik : i=k := by apply Fin.ext; dsimp [u] at z; omega
    have jl : j=l := by apply Fin.ext; dsimp [v] at z'; omega
    simp [ik,jl]
  by_contra un
  have vn : v≠0 := by
    intro z
    simpa [z,un,ha] using rel
  have absrel := congrArg abs rel
  rw [abs_mul,abs_mul] at absrel
  have up : 0 < |u| := abs_pos.mpr un
  have vp : 0 < |v| := abs_pos.mpr vn
  have ub : |u| ≤ 4 := by rw [abs_le]; dsimp [u]; constructor <;> omega
  have vb : |v| ≤ 4 := by rw [abs_le]; dsimp [v]; constructor <;> omega
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,min_eq_left h] at no
    exact short_ratio (abs_pos.mpr ha) h no vp vb up ub absrel.symm
  · rw [max_eq_left h,min_eq_right h] at no
    exact short_ratio (abs_pos.mpr hb) h no up ub vp vb absrel

private theorem all_indices (t : SumIndex) : ∃ p : Cell × Cell, pairIndex p=t := by
  exact (by decide +kernel : ∀ z : SumIndex, ∃ p : Cell × Cell, pairIndex p=z) t

/-- This covers unordered or ordered summands and permits the two summands to coincide. -/
theorem eight_lines_pair_sums {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j)) :
    (∀ p q : Cell × Cell, pairSum g p=pairSum g q ↔ pairIndex p=pairIndex q) ∧
    (Finset.univ.image (pairSum g)).card=25 := by
  let m := g 1 1
  let a := g 0 0-m
  let b := g 0 2-m
  have norm : g=grid m a b := ((lines_iff g s).mp lines).2
  have pos : ∀ i j, PositiveSquare (grid m a b i j) := by rw [←norm]; exact sq
  have inj : (grid m a b).Injective2 := by rw [←norm]; exact distinct
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff pos).mp inj
  have one := sumValue_injective (m:=m) (square_grid_ratio_excluded pos ha hb) ha hb
  have value (p) : pairSum g p=sumValue m a b (pairIndex p) := by
    rw [norm,pairSum_eq]
  constructor
  · intro p q
    rw [value,value,one.eq_iff]
  · have image_eq : Finset.univ.image (pairSum g)=Finset.univ.image (sumValue m a b) := by
      ext z
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨_,(value p).symm⟩
      · rintro ⟨t,rfl⟩
        obtain ⟨p,rfl⟩ := all_indices t
        exact ⟨p,value p⟩
    rw [image_eq,Finset.card_image_of_injective _ one]
    decide

/-- Reversing a progression gives two ordered triples for each of the eight
nonconstant three-term arithmetic progressions among the nine square entries. -/
theorem eight_lines_three_term_count {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j)) :
    (Finset.univ.filter (fun t : Cell × Cell × Cell =>
      t.1≠t.2.2 ∧ pairSum g (t.1,t.2.2)=pairSum g (t.2.1,t.2.1))).card=16 := by
  have coll := (eight_lines_pair_sums lines distinct sq).1
  simp_rw [coll]
  decide +kernel

/-- Count ordered endpoint pairs with a prescribed physical cell as their midpoint. -/
theorem eight_lines_midpoints {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (c : Cell) :
    (Finset.univ.filter (fun t : Cell × Cell =>
      t.1≠t.2 ∧ pairSum g t=pairSum g (c,c))).card =
      if c=(1,1) then 8 else if c.1≠1 ∧ c.2≠1 then 2 else 0 := by
  simp_rw [(eight_lines_pair_sums lines distinct sq).1]
  exact (by decide +kernel : ∀ j : Cell,
    (Finset.univ.filter (fun t : Cell × Cell =>
      t.1≠t.2 ∧ pairIndex t=pairIndex (j,j))).card =
      if j=(1,1) then 8 else if j.1≠1 ∧ j.2≠1 then 2 else 0) c

#print axioms eight_lines_midpoints
#print axioms eight_lines_three_term_count
#print axioms eight_lines_pair_sums
end MagicSquareCenter.FourCell
