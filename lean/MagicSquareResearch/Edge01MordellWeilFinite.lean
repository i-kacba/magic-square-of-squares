import MagicSquareResearch.Edge01MordellWeilOrdinary
import MagicSquareResearch.Edge01MordellWeilRamified
import MagicSquareResearch.Edge01MordellWeilTranslation
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Mordell–Weil descent on the affine divisor class group of the 24/25 edge. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
noncomputable section

/-- The projective quartics compute actual doubling on all reduced charts. -/
theorem agrees_all (G : DivisorClass) : agrees G := by
  let A := reducedChart G
  by_cases d : A.u.natDegree=2
  · by_cases n : norm2 (-A.u.coeff 1) (A.u.coeff 0) (A.v.coeff 0) (A.v.coeff 1)=0
    · exact ramified_double d n
    · exact ordinary_double d n
  by_cases e : A.u.natDegree=1
  · exact theta_double e
  have bound : A.u.natDegree≤2 := (reduced_spec G).1.1
  have zero := chart_degree_zero (A:=A) (by omega)
  rw [(reduced_spec G).2] at zero
  exact zero ▸ agrees_zero

/-- Quartic height growth on the exact curve, uniformly through the theta and branch loci. -/
theorem doubling_lower : ∃ C : ℝ, ∀ G, 4*kummerHeight G-C≤kummerHeight (2 • G) := by
  obtain ⟨c,hc⟩ := Height.logHeight_eval_ge' (M:=4) (N:=4) bezout_homogeneous
  refine ⟨-c,fun G => ?_⟩
  let v := coordinates (reducedChart G)
  have K := surface_chart (reduced_spec G).1
  have H := hc form (x:=v) (bezout_at v K)
  obtain ⟨a,ha,ev⟩ := agrees_all G
  have E : (fun j => (form j).eval v)=a • coordinates (reducedChart (2 • G)) := by
    funext j
    rw [form_eval]
    exact congrFun ev j
  rw [E,Height.logHeight_smul_eq_logHeight _ ha] at H
  change 4*Height.logHeight v-(-c)≤Height.logHeight (coordinates (reducedChart (2 • G)))
  norm_num at H
  linarith

/-- Finiteness of the weak Mordell–Weil quotient suffices, with no supplied representatives. -/
theorem fg_of_finite_index (small : (doubles DivisorClass).FiniteIndex) :
    AddGroup.FG DivisorClass := by
  let _ := northcott_kummerHeight
  obtain ⟨L,hL,hT⟩ := uniform_translation_bound
  obtain ⟨C,hC⟩ := doubling_lower
  exact fg_of_power_descent small hL hC hT

theorem fg_of_finite_quotient [Finite (DivisorClass ⧸ doubles DivisorClass)] :
    AddGroup.FG DivisorClass :=
  fg_of_finite_index AddSubgroup.finiteIndex_of_finite_quotient

theorem fg_of_finite_image (image : (Set.range etaleEvaluation).Finite) :
    AddGroup.FG DivisorClass :=
  fg_of_finite_index (doubles_finiteIndex_of_finite_image image)

theorem fg_of_image_embedding {S : Type*} [Finite S] (e : Set.range etaleEvaluation ↪ S) :
    AddGroup.FG DivisorClass :=
  fg_of_finite_index (doubles_finiteIndex_of_embedding e)

theorem rank_of_radical_image
    (e : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x}) :
    Module.rank ℤ DivisorClass≤1 :=
  rank_of_etale_evaluation (fg_of_image_embedding e)
    (fun G => (etaleEvaluation_eq_zero_iff_double G).mp) e

theorem edge_collision_of_radical_image
    (e : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x})
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 :=
  edge_collision_of_pairing_image (fg_of_image_embedding e) e hl hu hs

/-- A list covering the actual image suffices, even if it has repetitions. -/
theorem edge_collision_of_eight_values (values : Fin 8 → EtaleSquareClasses)
    (cover : ∀ G, ∃ i, values i=etaleEvaluation G)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  apply Edge01SelmerRank.edge_collision_of_eight_values _ values cover hl hu hs
  apply fg_of_finite_image
  exact (Set.finite_range values).subset (by rintro _ ⟨G,rfl⟩; exact cover G)

#print axioms agrees_all
#print axioms doubling_lower
#print axioms fg_of_finite_index
#print axioms fg_of_finite_quotient
#print axioms fg_of_finite_image
#print axioms fg_of_image_embedding
#print axioms rank_of_radical_image
#print axioms edge_collision_of_radical_image
#print axioms edge_collision_of_eight_values
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
