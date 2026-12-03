import MagicSquareResearch.Edge01SelmerRankHalfNormChart
import MagicSquareResearch.Edge01SelmerRankHalfNormalizeChart
import MagicSquareResearch.Edge01SelmerRankBridge

/-! Exact kernel of the three-factor evaluation and the resulting fixed-edge criterion. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel
noncomputable section

/-- A trivial evaluation in all three factors is equivalent to halving
in the affine divisor class group used by the period computation. -/
theorem etaleEvaluation_eq_zero_iff_double (G : DivisorClass) :
    etaleEvaluation G = 0 ↔ ∃ B : DivisorClass, 2 • B = G := by
  constructor
  · apply halving_of_quadratic_polynomial
    intro A d sign unrepeated roots
    obtain ⟨W₀,S₀,n,hn,raw⟩ := raw_norm_for_chart A d unrepeated roots
    obtain ⟨W,S,hs,factor,sheet⟩ := normalize_quadratic_chart_norm A d sign unrepeated hn raw
    exact ⟨W,S,-1,by norm_num,hs,factor,sheet⟩
  · rintro ⟨B,rfl⟩
    exact etaleEvaluation_double B

/-- The arithmetic assumptions remaining after exact halving. -/
theorem edge_collision_of_pairing_image
    (fg : AddGroup.FG DivisorClass)
    (coord : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x})
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 :=
  edge_collision_of_etale_evaluation fg (fun G => (etaleEvaluation_eq_zero_iff_double G).mp)
    coord hl hu hs

/-- Eight explicit value triples suffice, allowing repetitions. -/
theorem edge_collision_of_eight_values
    (fg : AddGroup.FG DivisorClass) (values : Fin 8 → EtaleSquareClasses)
    (cover : ∀ G, ∃ i, values i = etaleEvaluation G)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  classical
  have inList (x : Set.range etaleEvaluation) : ∃ i, values i=x.val := by
    obtain ⟨G,hG⟩ := x.property
    rw [←hG]
    exact cover G
  choose code lookup using inList
  let bits : Fin 8 ≃ (Fin 3 → ZMod 2) := Fintype.equivOfCardEq (by decide)
  let label (x : Set.range etaleEvaluation) : SelmerCoordinates :=
    ![bits (code x) 0,bits (code x) 1,bits (code x) 2,0,0]
  apply edge_collision_of_pairing_image fg _ hl hu hs
  refine ⟨fun x => ⟨label x,(inPairingRadical_iff _).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro x y heq
  have E : label x=label y := congrArg Subtype.val heq
  have ec : code x=code y := by
    apply bits.injective
    funext j
    fin_cases j
    · exact congrFun E 0
    · exact congrFun E 1
    · exact congrFun E 2
  exact Subtype.ext ((lookup x).symm.trans (ec ▸ lookup y))

#print axioms etaleEvaluation_eq_zero_iff_double
#print axioms edge_collision_of_eight_values
#print axioms edge_collision_of_pairing_image
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
