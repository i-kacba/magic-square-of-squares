import MagicSquareResearch.MixedCantorLogPadic

/-! The contribution of the certified local coordinates to the logarithm.
The two geometric laws concerning Jacobian reduction and the logarithm remain
explicit hypotheses. -/
namespace MagicSquareCenter.MixedCantorLog
noncomputable section

local instance primeSevenAtLogBridge : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]

private theorem unit_of_residue_nonzero {z : Z₇} (h : residue7 z≠0) : IsUnit z := by
  apply PadicInt.isUnit_iff.mpr
  exact le_antisymm z.property (le_of_not_gt (fun hz => h ((residue_eq_zero_iff_small z).mpr hz)))

private theorem slope_residues (P : LocalPair seed 32 16 23 14) :
    residue7 P.xOrd=4 ∧ residue7 P.xBranch=2 ∧
    residue7 (2*(P.d*P.xOrd+P.c))=(2 : ZMod 7)*2 ∧
    residue7 (modelDerivative P.xBranch)=modelDerivative (2 : ZMod 7) := by
  have x₄ : residue7 P.xOrd=4 := by
    rw [←residue_compatible, P.xOrd_residue]
    decide +kernel
  have x₂ : residue7 P.xBranch=2 := by
    rw [←residue_compatible, P.xBranch_residue]
    decide +kernel
  have y₄ : residue7 (P.d*P.xOrd+P.c)=2 := by
    rw [←residue_compatible, P.yOrd_residue]
    decide +kernel
  refine ⟨x₄,x₂,?_,?_⟩
  · rw [map_mul, map_ofNat, y₄]
  · simp only [modelDerivative, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, x₂]

theorem regular_parameters (P : LocalPair seed 32 16 23 14) :
    IsUnit (2*(P.d*P.xOrd+P.c)) ∧ IsUnit (modelDerivative P.xBranch) := by
  obtain ⟨_,_,ord,branch⟩ := slope_residues P
  exact ⟨unit_of_residue_nonzero (by rw [ord,ordinary_and_branch.1]; decide),
    unit_of_residue_nonzero (by rw [branch,ordinary_and_branch.2]; decide)⟩

def firstOrder (P : LocalPair seed 32 16 23 14) (ord branch : Z₇) : ZMod 7 × ZMod 7 :=
  let o := residue7 ord * (residue7 (2*(P.d*P.xOrd+P.c)))⁻¹
  let b := residue7 branch * (residue7 (modelDerivative P.xBranch))⁻¹
  (o+b, residue7 P.xOrd*o+residue7 P.xBranch*b)

theorem first_order_eq (P : LocalPair seed 32 16 23 14) {ord branch : Z₇}
    (ho : residue7 ord=1) (hb : residue7 branch=(-1 : ZMod 7)) :
    firstOrder P ord branch=directionTen := by
  obtain ⟨x₄,x₂,ordinarySlope,branchSlope⟩ := slope_residues P
  simp only [firstOrder, directionTen, ordinarySlope, branchSlope, x₄, x₂, ho, hb]

def reduceDirection : (Z₇ × Z₇) →+ (ZMod 7 × ZMod 7) :=
  residue7.toAddMonoidHom.prodMap residue7.toAddMonoidHom

section Jacobian
variable {J J₇ : Type*} [AddCommGroup J] [AddCommGroup J₇]
variable (classOf : Chart → J) (red : J →+ J₇)

def delta (same : red (classOf eleven)=red (classOf seed)) : red.ker :=
  ⟨classOf eleven-classOf seed, by simpa only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using same⟩

theorem delta_eq_ten (H : CantorInterpretation classOf)
    (same : red (classOf eleven)=red (classOf seed)) :
    (delta classOf red same : J) = 10 • classOf seed := by
  change classOf eleven-classOf seed=_
  rw [eleven_class H]
  abel

/-- Here the supplied logarithm is already divided by seven. The local law says
that the abelian integral of the two regular differentials modulo 49 is its
first-order term along the two parameters of the translated divisor. -/
theorem normalized_log_forty (H : CantorInterpretation classOf)
    (same : red (classOf eleven)=red (classOf seed))
    (log : red.ker →+ (Z₇ × Z₇))
    (localLaw : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (ord branch : Z₇),
      Q.xOrd-P.xOrd=7*ord →
      (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)=7*branch →
      reduceDirection (log (delta classOf red same)) = firstOrder P ord branch) :
    ∃ D : red.ker, (D : J)=40 • classOf seed ∧ reduceDirection (log D)=(4,3) := by
  obtain ⟨P⟩ := seed_pair
  obtain ⟨Q⟩ := eleven_pair
  obtain ⟨ord,branch,hOrd,hBranch,rOrd,rBranch⟩ := local_changes P Q
  have residue := (localLaw P Q ord branch hOrd hBranch).trans (first_order_eq P rOrd rBranch)
  refine ⟨4 • delta classOf red same, ?_, ?_⟩
  · change 4 • (delta classOf red same : J) = 40 • classOf seed
    rw [delta_eq_ten classOf red H same, ←mul_nsmul]
  · rw [map_nsmul, map_nsmul, residue]
    exact four_times_direction_ten

end Jacobian

theorem exists_unit_annihilator (v : Z₇ × Z₇) (hv : reduceDirection v=(4,3)) :
    ∃ a b : Z₇, IsUnit a ∧ IsUnit b ∧ a*v.1+b*v.2=0 := by
  have fst : residue7 v.1=4 := congrArg Prod.fst hv
  have snd : residue7 v.2=3 := congrArg Prod.snd hv
  refine ⟨v.2, -v.1, unit_of_residue_nonzero (by rw [snd]; decide), ?_, by ring⟩
  apply unit_of_residue_nonzero
  rw [map_neg, fst]
  decide

#print axioms regular_parameters
#print axioms first_order_eq
#print axioms delta_eq_ten
#print axioms normalized_log_forty
#print axioms exists_unit_annihilator

end
end MagicSquareCenter.MixedCantorLog

