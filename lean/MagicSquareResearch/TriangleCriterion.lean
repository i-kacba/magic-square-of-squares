import MagicSquareResearch.HypotenuseResidues
import MagicSquareResearch.EdgeCriterion

/-! Four corner-square tests on two primitive Pythagorean triangles
give an exact filtered search for the official target. -/
namespace MagicSquareTriangleCriterion
open MagicSquareCenter MagicSquareCircleHeight MagicSquareCircleAxis MagicSquareHypotenuse

def Allowed (h : ℕ) : Prop :=
  IsSquare (h:ZMod 7) ∧ IsSquare (h:ZMod 31) ∧ IsSquare (h:ZMod 47)

theorem product_identities (T S : Triangle) :
    let m : ℤ := T.h*S.h
    let a := T.a*S.a
    let b := T.b*S.b
    (m-a-b)*(m-a+b)=(T.a*S.h-S.a*T.h)^2 ∧
    (m+a-b)*(m+a+b)=(T.a*S.h+S.a*T.h)^2 ∧
    (m-a-b)*(m+a-b)=(T.b*S.h-S.b*T.h)^2 := by
  dsimp only
  have t := T.circle
  have s := S.circle
  constructor
  · linear_combination -(S.b^2)*t-(T.h:ℤ)^2*s+T.a^2*s
  constructor
  · linear_combination -(S.b^2)*t-(T.h:ℤ)^2*s+T.a^2*s
  · linear_combination -(S.a^2)*t-(T.h:ℤ)^2*s+T.b^2*s

theorem squares_of_corner_pairs {e : ℕ} (T S : Triangle) (he : 0 < e)
    (eq : e^2 = T.h*S.h)
    (pos : ∀ i j, 0 < grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j)
    (ac : Pair ((e:ℤ)^2) (T.a*S.a)) (bd : Pair ((e:ℤ)^2) (T.b*S.b)) :
    ∀ i j, PositiveSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j) := by
  apply MagicSquareEdgeCriterion.positive_squares_of_tests he pos
  have ps {z : ℤ} (p : 0<z) (sq : IsSquare z) : PositiveSquare z := by
    obtain ⟨r,er⟩ := sq.exists_sq
    exact ⟨p,r.natAbs,by simpa using er⟩
  have eprod : (e:ℤ)^2=(T.h:ℤ)*S.h := by exact_mod_cast eq
  obtain ⟨j,k,l⟩ := product_identities T S
  refine ⟨ps (by simpa [grid] using pos 2 2) ac.2,ps (by simpa [grid] using pos 0 0) ac.1,
    ps (by simpa [grid] using pos 2 0) bd.2,ps (by simpa [grid] using pos 0 2) bd.1,?_,?_,?_⟩
  all_goals rw [eprod]
  · exact (isSquare_iff_exists_sq _).mpr ⟨_,j⟩
  · exact (isSquare_iff_exists_sq _).mpr ⟨_,k⟩
  · exact (isSquare_iff_exists_sq _).mpr ⟨_,l⟩

theorem official_iff_filtered_triangles :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
    ∃ (e : ℕ) (T S : Triangle),
      let a := T.a*S.a
      let b := T.b*S.b
      let m := (e:ℤ)^2
      0<e ∧ e^2=T.h*S.h ∧ Allowed T.h ∧ Allowed S.h ∧
      (grid m a b).Injective2 ∧ (∀ i j, 0<grid m a b i j) ∧ Pair m a ∧ Pair m b := by
  constructor
  · intro official
    obtain ⟨e,a,b,he,inj,sq,prim,_⟩ := official_iff_minimal_primitive_centered.mp official
    obtain ⟨T,S,eq,rfl,rfl⟩ := full_grid_triangles he prim sq
    obtain ⟨s7,s31,s47⟩ := hypotenuse_residues T S eq sq
    have test (i j : Fin 3) : IsSquare (grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j) := by
      obtain ⟨_,r,er⟩ := sq i j
      exact ⟨r,by simpa [pow_two] using er⟩
    exact ⟨e,T,S,he,eq,⟨s7.1,s31.1,s47.1⟩,⟨s7.2,s31.2,s47.2⟩,inj,fun i j => (sq i j).1,
      ⟨by simpa [grid] using test 0 0,by simpa [grid] using test 2 2⟩,
      ⟨by simpa [grid] using test 0 2,by simpa [grid] using test 2 0⟩⟩
  · rintro ⟨e,T,S,he,eq,_,_,inj,pos,ac,bd⟩
    exact official_iff_centered.mpr ⟨e,T.a*S.a,T.b*S.b,he,inj,squares_of_corner_pairs T S he eq pos ac bd⟩

#print axioms product_identities
#print axioms official_iff_filtered_triangles
end MagicSquareTriangleCriterion

