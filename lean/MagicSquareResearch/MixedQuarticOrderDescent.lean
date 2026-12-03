import MagicSquareResearch.MixedQuarticOrderUnitClasses

/-! Reconstruction of the global mask from the ideal valuation parity. -/
namespace MixedQuarticOrder

open Ideal NumberField UniqueFactorizationMonoid
open scoped NumberField BigOperators Classical

noncomputable section

def dyadicOne : Ideal O := Ideal.span {piOne}
def dyadicTwo : Ideal O := Ideal.span {piTwo}

def idealExponent (I P : Ideal O) : ℕ := (normalizedFactors I).count P

private theorem ideal_product {I : Ideal O} (h : I≠⊥) :
    I = ∏ P ∈ (normalizedFactors I).toFinset, P ^ idealExponent I P := by
  unfold idealExponent
  rw [←Finset.prod_multiset_count,Ideal.prod_normalizedFactors_eq_self h]

theorem ideal_of_parities {I : Ideal O} (I0 : I≠⊥) (d : Fin 2)
    (H₁ : idealExponent I dyadicOne % 2=d.val) (H₂ : idealExponent I dyadicTwo % 2=d.val)
    (H : ∀ P : Ideal O, Prime P → P≠dyadicOne → P≠dyadicTwo → Even (idealExponent I P)) :
    ∃ J : Ideal O, I=(dyadicOne*dyadicTwo)^d.val*J^2 := by
  let S := (normalizedFactors I).toFinset ∪ {dyadicOne,dyadicTwo}
  let j (P : Ideal O) := P^(idealExponent I P/2)
  let f (P : Ideal O) := if P=dyadicOne then dyadicOne^d.val else 1
  let g (P : Ideal O) := if P=dyadicTwo then dyadicTwo^d.val else 1
  have n : dyadicOne≠dyadicTwo := dyadic_ideals_distinct
  have products : I = ∏ P ∈ S, P ^ idealExponent I P := by
    conv_lhs => rw [ideal_product I0]
    apply Finset.prod_subset Finset.subset_union_left
    intro P _ absent
    have Z : idealExponent I P=0 :=
      Multiset.count_eq_zero_of_notMem (fun m => absent (Multiset.mem_toFinset.mpr m))
    rw [Z,pow_zero]
  have sep (P : Ideal O) : P^idealExponent I P = (f P*g P)*j P^2 := by
    by_cases A : P=dyadicOne
    · subst P
      have count : idealExponent I dyadicOne = d.val + (idealExponent I dyadicOne/2)*2 := by omega
      have F : f dyadicOne=dyadicOne^d.val := by simp [f]
      have G : g dyadicOne=1 := by simp [g,n]
      dsimp only [j]
      rw [F,G,mul_one,←pow_mul,←pow_add]
      exact congrArg (fun k : ℕ => dyadicOne^k) count
    · by_cases B : P=dyadicTwo
      · subst P
        have count : idealExponent I dyadicTwo = d.val + (idealExponent I dyadicTwo/2)*2 := by omega
        have F : f dyadicTwo=1 := by simp [f,n.symm]
        have G : g dyadicTwo=dyadicTwo^d.val := by simp [g]
        dsimp only [j]
        rw [F,G,one_mul,←pow_mul,←pow_add]
        exact congrArg (fun k : ℕ => dyadicTwo^k) count
      · simp only [f,g,j,if_neg A,if_neg B,one_mul,←pow_mul]
        by_cases present : P ∈ normalizedFactors I
        · obtain ⟨k,K⟩ := H P (prime_of_normalized_factor P present) A B
          congr 1
          omega
        · rw [show idealExponent I P=0 from Multiset.count_eq_zero_of_notMem present]
  have one_mem : dyadicOne ∈ S := by simp [S]
  have two_mem : dyadicTwo ∈ S := by simp [S]
  refine ⟨S.prod j,?_⟩
  conv_lhs => rw [products]
  simp_rw [sep]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow]
  have F : S.prod f=dyadicOne^d.val :=
    Finset.prod_ite_eq_of_mem' S dyadicOne (fun _ => dyadicOne^d.val) one_mem
  have G : S.prod g=dyadicTwo^d.val :=
    Finset.prod_ite_eq_of_mem' S dyadicTwo (fun _ => dyadicTwo^d.val) two_mem
  rw [F,G,mul_pow]

/-- The four global representatives generate every integral input with the
valuation pattern supplied by the descent. -/
theorem global_masks_of_parities {beta : O} (B : beta≠0) (d : Fin 2)
    (H₁ : idealExponent (Ideal.span {beta}) dyadicOne % 2=d.val)
    (H₂ : idealExponent (Ideal.span {beta}) dyadicTwo % 2=d.val)
    (H : ∀ P : Ideal O, Prime P → P≠dyadicOne → P≠dyadicTwo →
      Even (idealExponent (Ideal.span {beta}) P)) :
    ∃ (a b c : Fin 2) (z : O),
      beta=(-1:O)^a.val*thetaInt^b.val*eta^c.val*(piOne*piTwo)^d.val*z^2 := by
  have I0 : Ideal.span {beta}≠(⊥:Ideal O) := by simp [B]
  obtain ⟨J,E⟩ := ideal_of_parities I0 d H₁ H₂ H
  exact square_ideal_classes d (by simpa [dyadicOne,dyadicTwo,Ideal.span_singleton_mul_span_singleton] using E)

theorem norm_square_of_parities {beta : O} (B : beta≠0) (d : Fin 2)
    (H₁ : idealExponent (Ideal.span {beta}) dyadicOne % 2=d.val)
    (H₂ : idealExponent (Ideal.span {beta}) dyadicTwo % 2=d.val)
    (H : ∀ P : Ideal O, Prime P → P≠dyadicOne → P≠dyadicTwo →
      Even (idealExponent (Ideal.span {beta}) P)) :
    IsSquare (Algebra.norm ℤ beta) := by
  obtain ⟨a,b,c,z,E⟩ := global_masks_of_parities B d H₁ H₂ H
  refine (isSquare_iff_exists_sq _).mpr ⟨(2:ℤ)^d.val*Algebra.norm ℤ z,?_⟩
  rw [E]
  simp only [map_mul,map_pow,norm_negative_one,norm_theta,norm_eta,norms_dyadic.1,norms_dyadic.2,
    one_pow,one_mul]
  fin_cases d <;> norm_num [pow_two] <;> ring

#print axioms ideal_of_parities
#print axioms norm_square_of_parities
#print axioms global_masks_of_parities
end
end MixedQuarticOrder
