import MagicSquareResearch.EdgePoleCenterComplete
import MagicSquareResearch.EdgePoleReconstruction

/-! The two descriptions of a noncolliding point agree at its primitive height. -/
namespace MagicSquareCenter.EdgePole

open MagicSquares.Witness MagicSquares.Witness.EdgeSieve

theorem primitive_edge_iff {v : ℚ} (lo : -25<v) (hi : v<25) :
    (SmoothEdge.SixSquares v ∧ v^2≠576) ↔
      ∃ (f : ℕ) (a b : ℤ), 0<f ∧ v.den=f^2 ∧
        a+b=24*(f:ℤ)^2 ∧ a-b=v.num ∧
        Primitive (grid (((5*f:ℕ):ℤ)^2) a b) ∧
        (grid (((5*f:ℕ):ℤ)^2) a b).Injective2 ∧
        ∀ i j, PositiveSquare (grid (((5*f:ℕ):ℤ)^2) a b i j) := by
  constructor
  · rintro ⟨six,ne⟩
    obtain ⟨f,a,b,fp,den,sum,diff,prim,sq,inj⟩ := six_to_primitive_grid lo hi six
    exact ⟨f,a,b,fp,den,sum,diff,prim,inj.mpr ne,sq⟩
  · rintro ⟨f,a,b,fp,den,sum,diff,_,inj,sq⟩
    have ep : 0<5*f := by omega
    have f0 : (f:ℚ)≠0 := by exact_mod_cast fp.ne'
    have pair : EdgePair a b (a+b) (a-b) := Or.inl ⟨rfl,rfl⟩
    have fixed : |normalizedCorner (5*f) (a+b)|=24/25 := by
      rw [sum,normalizedCorner]
      push_cast
      rw [show 24*(f:ℚ)^2/(5*f)^2=24/25 by field_simp [f0]; ring,abs_of_pos (by norm_num)]
    have value : normalizedCorner f (a-b)=v := by
      unfold normalizedCorner
      calc
        _ = (v.num:ℚ)/(v.den:ℚ) := by rw [diff,den]; push_cast <;> rfl
        _ = v := v.num_div_den
    have H := edge_to_six ep sq pair fixed
    rw [scaled_edge fp,value] at H
    obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
    have nc := noncollision fp ha hb pair fixed
    rw [value] at nc
    exact ⟨H.2.2,nc⟩

#print axioms primitive_edge_iff
end MagicSquareCenter.EdgePole
