import Mathlib

/-! A rank bound gives a principal multiple in the affine ideal class group. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open scoped nonZeroDivisors
noncomputable section

theorem multiple_of_rank_le_one {J : Type*} [AddCommGroup J]
    (rank : Module.rank ℤ J ≤ 1) (A B : J)
    (nontorsion : ∀ i : ℤ, i≠0 → i • A≠0) :
    ∃ m k : ℤ, m≠0 ∧ m • B=k • A := by
  by_contra! h
  have I : LinearIndependent ℤ ![B,A] := by
    apply LinearIndependent.pair_iff.mpr
    intro m k eq
    have hm : m=0 := by
      by_contra hm
      apply h m (-k) hm
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left eq
    subst m
    have E : k • A=0 := by simpa only [zero_smul,zero_add] using eq
    exact ⟨rfl,by_contra (fun hn => nontorsion k hn E)⟩
  have H : (2:Cardinal) ≤ Module.rank ℤ J := by simpa using I.cardinal_lift_le_rank
  exact (not_le_of_gt (by norm_num : (1:Cardinal)<2)) (H.trans rank)

/-- This is the class group of the given domain and the principal function is
an actual unit of its fraction field. -/
theorem principal_multiple_of_rank_le_one (R : Type*) [CommRing R] [IsDomain R]
    (rank : Module.rank ℤ (Additive (ClassGroup R)) ≤ 1)
    (A B : (FractionalIdeal R⁰ (FractionRing R))ˣ)
    (nontorsion : ∀ i : ℤ, i≠0 → i • Additive.ofMul (ClassGroup.mk (FractionRing R) A)≠0) :
    ∃ (m k : ℤ) (f : (FractionRing R)ˣ), m≠0 ∧
      A^k*toPrincipalIdeal R (FractionRing R) f=B^m := by
  obtain ⟨m,k,hm,h⟩ := multiple_of_rank_le_one rank
    (Additive.ofMul (ClassGroup.mk (FractionRing R) A))
    (Additive.ofMul (ClassGroup.mk (FractionRing R) B)) nontorsion
  have e : ClassGroup.mk (FractionRing R) (A^k)=ClassGroup.mk (FractionRing R) (B^m) := by
    apply Additive.ofMul.injective
    simpa only [map_zpow,ofMul_zpow] using h.symm
  obtain ⟨f,hf⟩ := ClassGroup.mk_eq_mk.mp e
  exact ⟨m,k,f,hm,hf⟩

#print axioms multiple_of_rank_le_one
#print axioms principal_multiple_of_rank_le_one

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

