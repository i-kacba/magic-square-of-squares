import MagicSquareResearch.MixedKummerPicardDescent
import MagicSquareResearch.MixedKummerTwoTorsion

/-! The explicit rational divisor P generates an infinite cyclic subgroup. -/
namespace MagicSquareCenter.MixedKummerPicard
open MixedCantorLog MixedCantorGeometry MixedDescentImage
noncomputable section

private abbrev P := classOf seed
private abbrev T := classOf branch
private abbrev mask := affineKummer.mask

private theorem mask_add (x y : AffinePicard) : mask (x+y)=mask x^^^mask y :=
  affineKummer.add x y

private theorem named_masks : mask T=3 ∧ mask P=4 := by
  obtain ⟨_,inj,t,p⟩ := dyadic_certificate
  exact ⟨inj (affineKummer.torsionImage.trans t.symm),inj (affineKummer.pointImage.trans p.symm)⟩

private theorem zero_mask : mask 0=0 := by
  have H := affineKummer.add 0 0
  rwa [zero_add,BitVec.xor_self] at H

private theorem double_mask (G : AffinePicard) : mask (2 • G)=0 := by
  rw [two_nsmul,mask_add,BitVec.xor_self]
  decide

private theorem multiple_mask (k : ℕ) : mask (k • P)=0 ∨ mask (k • P)=4 := by
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact Or.inl (by rw [add_smul,mask_add,BitVec.xor_self]; decide)
  · exact Or.inr (by rw [add_smul,mul_smul,one_smul,mask_add,double_mask,named_masks.2]; decide)

/-- Every positive multiple of the seed is nonzero. Its odd multiples have
mask four; the unique nonzero rational class of order two has mask three. -/
theorem seed_multiple_ne_zero (n : ℕ) (positive : 0<n) : n • classOf seed≠0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H
    rcases Nat.even_or_odd n with ⟨k,E⟩|⟨k,E⟩
    · have h₂ : 2 • (k • P)=0 := by simpa only [two_nsmul,←add_smul,←E] using H
      rcases (affine_two_torsion _).mp h₂ with half|half
      · exact ih k (by omega) (by omega) half
      · have m : mask (k • P)=3 := (congrArg mask half).trans named_masks.1
        rcases multiple_mask k with h0|h4
        · exact (by decide : (3 : BitVec 4)≠0) (m.symm.trans h0)
        · exact (by decide : (3 : BitVec 4)≠4) (m.symm.trans h4)
    · have m : mask (n • P)=4 := by
        rw [E,add_smul,mul_smul,one_smul,mask_add,double_mask,named_masks.2]
        decide
      have z : mask (n • P)=0 := (congrArg mask H).trans zero_mask
      exact (by decide : (0 : BitVec 4)≠4) (z.symm.trans m)

#print axioms seed_multiple_ne_zero
end
end MagicSquareCenter.MixedKummerPicard
