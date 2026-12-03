import MagicSquareResearch.SupportTorusRankTwoRows

/-! Two actual generating rows when the normalized prime-index matrix has rank at most two. -/
namespace MagicSquareSupportTorus

private theorem spanning_pair {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → Fin 4 → ℚ) (small : (Matrix.of R).rank ≤ 2) :
    ∃ i j : ι, ∀ k, ∃ a b : ℚ, ∀ l, R k l = a*R i l+b*R j l := by
  classical
  have dimension : Module.finrank ℚ (Submodule.span ℚ (Set.range R)) ≤ 2 := by
    have actual : (Matrix.of R).row=R := by funext i j; rfl
    rwa [Matrix.rank_eq_finrank_span_row,actual] at small
  obtain ⟨B,sub,card,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range R)
  have cases' : B.card=0 ∨ B.card=1 ∨ B.card=2 := by omega
  have cover : ∃ i j, (B:Set (Fin 4 → ℚ)) ⊆ {R i,R j} := by
    rcases cases' with z|o|t
    · exact ⟨Classical.arbitrary ι,Classical.arbitrary ι,by simp [Finset.card_eq_zero.mp z]⟩
    · obtain ⟨x,eq⟩ := Finset.card_eq_one.mp o
      obtain ⟨i,rfl⟩ := sub (show x∈B by simp [eq])
      exact ⟨i,i,by simp [eq]⟩
    · obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp t
      obtain ⟨i,rfl⟩ := sub (show x∈B by simp [eq])
      obtain ⟨j,rfl⟩ := sub (show y∈B by simp [eq])
      exact ⟨i,j,by simp [eq]⟩
  obtain ⟨i,j,C⟩ := cover
  refine ⟨i,j,fun k => ?_⟩
  have mem : R k∈Submodule.span ℚ (B : Set (Fin 4 → ℚ)) := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self k)
  obtain ⟨a,b,E⟩ := Submodule.mem_span_pair.mp (Submodule.span_mono C mem)
  exact ⟨a,b,fun l => (congrFun E l).symm⟩

/-- Two actual rows, their unequal omissions, and the assignment of every other row. -/
theorem rank_two_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → Fin 4 → ℚ) (extreme : ∀ i, ExtremalRow (R i))
    (separate : ∀ j l : Fin 4, j≠l → ¬((∀ i, R i j=R i l) ∨ (∀ i, R i j= -R i l)))
    (small : (Matrix.of R).rank ≤ 2) :
    ∃ i j : ι, ∃ m n : Fin 4, m≠n ∧ |R i m|<1 ∧ |R j n|<1 ∧
      (∀ k, k≠m → |R i k|=1) ∧ (∀ k, k≠n → |R j k|=1) ∧
      ∀ k, R k=R i ∨ R k= -R i ∨ R k=R j ∨ R k= -R j := by
  obtain ⟨i,j,span⟩ := spanning_pair R small
  have sep (r s : Fin 4) (ne : r≠s) :
      ¬((R i r=R i s ∧ R j r=R j s) ∨ (R i r= -R i s ∧ R j r= -R j s)) := by
    rintro (⟨A,B⟩|⟨A,B⟩)
    · apply separate r s ne (Or.inl ?_)
      intro k
      obtain ⟨a,b,h⟩ := span k
      rw [h r,h s,A,B]
    · apply separate r s ne (Or.inr ?_)
      intro k
      obtain ⟨a,b,h⟩ := span k
      rw [h r,h s,A,B]
      ring
  obtain ⟨m,n,ne,U,V,E,F⟩ := distinct_omissions (extreme i) (extreme j) sep
  exact ⟨i,j,m,n,ne,U,V,E,F,fun k => normalized_rank_two_rows (extreme i) (extreme j) sep (extreme k) (span k)⟩

#print axioms rank_two_partition
end MagicSquareSupportTorus
