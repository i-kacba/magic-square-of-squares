import MagicSquareResearch.MixedKummerPicardDescent

/-! The exact index of the subgroup of doubles, without finite generation. -/
namespace MagicSquareCenter.MixedKummerPicard
open MixedCantorLog MixedCantorGeometry MixedDescentImage
noncomputable section

abbrev doubles := (nsmulAddMonoidHom (α:=AffinePicard) 2).range

theorem affine_doubling_index : doubles.index=4 := by
  let T := classOf branch
  let P := classOf seed
  let m := affineKummer.mask
  have t : m T=3 := dyadic_certificate.2.1 (affineKummer.torsionImage.trans dyadic_certificate.2.2.1.symm)
  have p : m P=4 := dyadic_certificate.2.1 (affineKummer.pointImage.trans dyadic_certificate.2.2.2.symm)
  have zero : m 0=0 := by
    have H := affineKummer.add 0 0
    rwa [zero_add,BitVec.xor_self] at H
  have tp : m (T+P)=7 := by rw [show m (T+P)=m T^^^m P from affineKummer.add T P,t,p]; decide
  let repr : Fin 4 → AffinePicard := ![0,T,P,T+P]
  let send (j : Fin 4) : AffinePicard ⧸ doubles := (repr j : AffinePicard)
  have maskSame {a b : AffinePicard} (eq : (a : AffinePicard ⧸ doubles)=b) : m a=m b := by
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
    change 2 • z=a-b at hz
    have hz' : a=(z+z)+b := by rw [←two_nsmul,hz,sub_add_cancel]
    rw [hz']
    change affineKummer.mask ((z+z)+b)=affineKummer.mask b
    rw [affineKummer.add,affineKummer.add,BitVec.xor_self,BitVec.zero_xor]
  have code (j : Fin 4) : m (repr j)=(![0,3,4,7] : Fin 4 → BitVec 4) j := by
    fin_cases j
    · exact zero
    · exact t
    · exact p
    · exact tp
  have inj : Function.Injective send := by
    intro i j e
    have same := (code i).symm.trans ((maskSame e).trans (code j))
    have table : ∀ i j : Fin 4, (![0,3,4,7] : Fin 4 → BitVec 4) i =
        (![0,3,4,7] : Fin 4 → BitVec 4) j → i=j := by decide +kernel
    exact table i j same
  have sur : Function.Surjective send := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨z,x0|xT|xP|xTP⟩ := affine_four_cosets x
    · refine ⟨0,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-z,?_⟩⟩
      change 2 • (-z)=0-x
      rw [x0]; abel
    · refine ⟨1,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-z,?_⟩⟩
      change 2 • (-z)=T-x
      rw [xT]; dsimp [T]; abel
    · refine ⟨2,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-z,?_⟩⟩
      change 2 • (-z)=P-x
      rw [xP]; dsimp [P]; abel
    · refine ⟨3,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-z,?_⟩⟩
      change 2 • (-z)=(T+P)-x
      rw [xTP]; dsimp [T,P]; abel
  rw [AddSubgroup.index_eq_card,←Nat.card_congr (Equiv.ofBijective send ⟨inj,sur⟩)]
  exact Nat.card_fin 4

#print axioms affine_doubling_index
end
end MagicSquareCenter.MixedKummerPicard
