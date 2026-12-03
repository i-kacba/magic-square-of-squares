import MagicSquareResearch.SupportTorusRank

/-! The normalized valuation rows of a rank-two configuration have only two directions. -/
namespace MagicSquareSupportTorus

/-- A normalized row has at least three extremal entries. -/
def ExtremalRow (x : Fin 4 → ℚ) : Prop :=
  (∀ j, |x j| ≤ 1) ∧ ∃ i, ∀ j, j ≠ i → |x j| = 1

private theorem two_off (i k : Fin 4) : ∃ j l : Fin 4, j ≠ l ∧
    j ≠ i ∧ j ≠ k ∧ l ≠ i ∧ l ≠ k := by
  revert i k
  decide +kernel

private theorem endpoints {x : ℚ} (h : |x|=1) : x=1 ∨ x= -1 := by
  rcases le_total 0 x with pos | neg
  · exact Or.inl (by simpa [abs_of_nonneg pos] using h)
  · exact Or.inr (by rw [abs_of_nonpos neg] at h; linarith)

private theorem classify_corner {x y : ℚ} (X : |x|=1) (Y : |y|=1) :
    y=x ∨ y= -x := by
  rcases endpoints X with rfl|rfl <;> rcases endpoints Y with rfl|rfl <;> norm_num

/-- At most one column can lie in each of the two opposite corner pairs. -/
private theorem corner_unique {x y : Fin 4 → ℚ}
    (sep : ∀ i j, i ≠ j → ¬((x i=x j ∧ y i=y j) ∨ (x i= -x j ∧ y i= -y j)))
    {i j : Fin 4} (hi : |x i|=1) (hj : |x j|=1)
    (same : (y i=x i ∧ y j=x j) ∨ (y i= -x i ∧ y j= -x j)) : i=j := by
  by_contra ne
  apply sep i j ne
  rcases same with ⟨yi,yj⟩|⟨yi,yj⟩ <;> rw [yi,yj] <;>
    rcases endpoints hi with h|h <;> rcases endpoints hj with k|k <;> norm_num [h,k]

private theorem corners {x y : Fin 4 → ℚ} (X : ExtremalRow x) (Y : ExtremalRow y)
    (sep : ∀ i j, i ≠ j → ¬((x i=x j ∧ y i=y j) ∨ (x i= -x j ∧ y i= -y j))) :
    ∃ i j, |x i|=1 ∧ |x j|=1 ∧ y i=x i ∧ y j= -x j := by
  obtain ⟨m,hm⟩ := X.2
  obtain ⟨n,hn⟩ := Y.2
  obtain ⟨i,j,ne,im,inn,jm,jn⟩ := two_off m n
  have I := hm i im
  have J := hm j jm
  rcases classify_corner I (hn i inn) with si|si <;> rcases classify_corner J (hn j jn) with sj|sj
  · exact (ne (corner_unique sep I J (Or.inl ⟨si,sj⟩))).elim
  · exact ⟨i,j,I,J,si,sj⟩
  · exact ⟨j,i,J,I,sj,si⟩
  · exact (ne (corner_unique sep I J (Or.inr ⟨si,sj⟩))).elim

/-- An extremal row in the span of two normalized rows is parallel to one of them
if their four columns are pairwise distinct up to simultaneous negation. -/
theorem rank_two_row_directions {x y : Fin 4 → ℚ} (X : ExtremalRow x) (Y : ExtremalRow y)
    (sep : ∀ i j, i ≠ j → ¬((x i=x j ∧ y i=y j) ∨ (x i= -x j ∧ y i= -y j)))
    {a b : ℚ} (Z : ExtremalRow (fun j => a*x j + b*y j)) : a=0 ∨ b=0 := by
  by_contra! h
  obtain ⟨i,j,I,J,si,sj⟩ := corners X Y sep
  have plus : |a*x i+b*y i|=|a+b| := by rw [si,←add_mul,abs_mul,I,mul_one]
  have minus : |a*x j+b*y j|=|a-b| := by
    rw [sj,mul_neg,←sub_eq_add_neg,←sub_mul,abs_mul,J,mul_one]
  have bound : max |a+b| |a-b| ≤ 1 := max_le (plus ▸ Z.1 i) (minus ▸ Z.1 j)
  have different := (rectangle_corner_max h.1 h.2 (x:=0) (y:=0) (by norm_num) (by norm_num) (by norm_num)).2
  have maximal (k : Fin 4) (K : |a*x k+b*y k|=1) :
      (k=i ∧ |a+b|=1) ∨ (k=j ∧ |a-b|=1) := by
    have ext : |x k|=1 ∧ |y k|=1 := by
      by_contra! bad
      have inside : |x k|<1 ∨ |y k|<1 := by
        by_cases eq : |x k|=1
        · exact Or.inr (lt_of_le_of_ne (Y.1 k) (bad eq))
        · exact Or.inl (lt_of_le_of_ne (X.1 k) eq)
      have small := (rectangle_corner_max h.1 h.2 (X.1 k) (Y.1 k) inside).1.trans_le bound
      linarith
    rcases classify_corner ext.1 ext.2 with same|opp
    · have eq := corner_unique sep ext.1 I (Or.inl ⟨same,si⟩)
      exact Or.inl ⟨eq,plus.symm.trans (eq ▸ K)⟩
    · have eq := corner_unique sep ext.1 J (Or.inr ⟨opp,sj⟩)
      exact Or.inr ⟨eq,minus.symm.trans (eq ▸ K)⟩
  obtain ⟨m,hm⟩ := Z.2
  obtain ⟨u,v,ne,um,_,vm,_⟩ := two_off m m
  rcases maximal u (hm u um) with ⟨ui,U⟩|⟨uj,U⟩ <;> rcases maximal v (hm v vm) with ⟨vi,V⟩|⟨vj,V⟩
  · exact ne (ui.trans vi.symm)
  · exact different (U.trans V.symm)
  · exact different (V.trans U.symm)
  · exact ne (uj.trans vj.symm)

private theorem scalar_unit {x : Fin 4 → ℚ} {a : ℚ} (X : ExtremalRow x)
    (Z : ExtremalRow (fun j => a*x j)) : a=1 ∨ a= -1 := by
  obtain ⟨i,I⟩ := X.2
  obtain ⟨j,J⟩ := Z.2
  obtain ⟨k,_,_,ki,kj,_,_⟩ := two_off i j
  have E := J k kj
  dsimp only at E
  rw [abs_mul,I k ki,mul_one] at E
  exact endpoints E

theorem normalized_rank_two_rows {x y z : Fin 4 → ℚ} (X : ExtremalRow x) (Y : ExtremalRow y)
    (sep : ∀ i j, i ≠ j → ¬((x i=x j ∧ y i=y j) ∨ (x i= -x j ∧ y i= -y j)))
    (Z : ExtremalRow z) (span : ∃ a b : ℚ, ∀ j, z j = a*x j+b*y j) :
    z=x ∨ z= -x ∨ z=y ∨ z= -y := by
  obtain ⟨a,b,h⟩ := span
  have eq := funext h
  subst z
  rcases rank_two_row_directions X Y sep Z with rfl|rfl
  · have S : ExtremalRow (fun j => b*y j) := by simpa only [zero_mul,zero_add] using Z
    rcases scalar_unit Y S with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl (by funext j; simp)))
    · exact Or.inr (Or.inr (Or.inr (by funext j; simp)))
  · have S : ExtremalRow (fun j => a*x j) := by simpa only [zero_mul,add_zero] using Z
    rcases scalar_unit X S with rfl|rfl
    · exact Or.inl (by funext j; simp)
    · exact Or.inr (Or.inl (by funext j; simp))

theorem distinct_omissions {x y : Fin 4 → ℚ} (X : ExtremalRow x) (Y : ExtremalRow y)
    (sep : ∀ i j, i ≠ j → ¬((x i=x j ∧ y i=y j) ∨ (x i= -x j ∧ y i= -y j))) :
    ∃ m n, m≠n ∧ |x m|<1 ∧ |y n|<1 ∧ (∀ j, j≠m → |x j|=1) ∧ (∀ j, j≠n → |y j|=1) := by
  obtain ⟨i,j,I,J,si,sj⟩ := corners X Y sep
  have inside (k : Fin 4) (ki : k≠i) (kj : k≠j) : |x k|<1 ∨ |y k|<1 := by
    by_contra! h
    have xi := le_antisymm (X.1 k) h.1
    have yi := le_antisymm (Y.1 k) h.2
    rcases classify_corner xi yi with s|s
    · exact ki (corner_unique sep xi I (Or.inl ⟨s,si⟩))
    · exact kj (corner_unique sep xi J (Or.inr ⟨s,sj⟩))
  obtain ⟨u,v,ne,ui,uj,vi,vj⟩ := two_off i j
  obtain ⟨m,M⟩ := X.2
  obtain ⟨n,N⟩ := Y.2
  have xm (k : Fin 4) (small : |x k|<1) : k=m := by by_contra h; linarith [M k h]
  have yn (k : Fin 4) (small : |y k|<1) : k=n := by by_contra h; linarith [N k h]
  rcases inside u ui uj with U|U <;> rcases inside v vi vj with V|V
  · exact (ne ((xm u U).trans (xm v V).symm)).elim
  · exact ⟨u,v,ne,U,V,xm u U ▸ M,yn v V ▸ N⟩
  · exact ⟨v,u,ne.symm,V,U,xm v V ▸ M,yn u U ▸ N⟩
  · exact (ne ((yn u U).trans (yn v V).symm)).elim

#print axioms distinct_omissions
#print axioms normalized_rank_two_rows
#print axioms rank_two_row_directions
end MagicSquareSupportTorus
