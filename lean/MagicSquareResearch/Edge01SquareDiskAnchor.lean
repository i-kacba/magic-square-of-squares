import MagicSquareResearch.Edge01SquareDiskPeriods

/-! Reduction of the two analytic anchor coordinates after dividing by 43. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "residue" => PadicInt.toZMod (p := 43)

theorem normalized_primitive (c : ℕ → O) (t : O) :
    ∃ z : O, (z:K)=primitive c (43*(t:K))/43 ∧ residue z=residue (c 0*t) := by
  let q : K := 43*(t:K)
  have pn : ‖(43:K)‖=(1:ℝ)/43 := by
    simpa [one_div] using (Padic.norm_p (p:=43))
  have small : ‖q‖≤(1:ℝ)/43 := by
    dsimp only [q]
    rw [norm_mul,pn]
    exact mul_le_of_le_one_right (by norm_num) t.property
  let err : K := (primitive c q-(c 0:K)*q)/43
  have bound : ‖err‖ ≤ (1:ℝ)/43 := by
    dsimp only [err]
    rw [norm_div,pn]
    have h := primitive_error c small
    calc
      _ ≤ ‖q‖^2/((1:ℝ)/43) := div_le_div_of_nonneg_right h (by norm_num)
      _ ≤ ((1:ℝ)/43)^2/((1:ℝ)/43) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small 2) (by norm_num)
      _ = _ := by norm_num
  let e : O := ⟨err,bound.trans (by norm_num)⟩
  have red0 : residue e=0 := by
    have small : ‖e‖<1 := (PadicInt.norm_def (z:=e)).trans_lt (bound.trans_lt (by norm_num))
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd e).mp small
  refine ⟨c 0*t+e,?_,by rw [map_add,red0,add_zero]⟩
  rw [PadicInt.coe_add,PadicInt.coe_mul]
  change ((c 0:O):K)*(t:K)+(primitive c q-(c 0:K)*q)/43=primitive c q/43
  field_simp
  dsimp only [q]
  ring

/-- If the two parameter differences of the translated anchor divide by
43 to residues 41 and 26, the integral periods reduce to (36,14).
The hypotheses on the constant coefficients are those of dx/(2y)
and x dx/(2y) at (1,3) and at the branch point (0,0). -/
theorem anchor_period_residues (P₀ P₁ W₀ W₁ : ℕ → O) (a b : O)
    (ah : residue a=41) (bh : residue b=26)
    (p₀ : residue (P₀ 0)=1/6) (p₁ : residue (P₁ 0)=1/6)
    (w₀ : residue (W₀ 0)=1/5040) (w₁ : residue (W₁ 0)=0) :
    ∃ L₀ L₁ : O, residue L₀=36 ∧ residue L₁=14 ∧
      (L₀:K)=(primitive P₀ (43*(a:K))+primitive W₀ (43*(b:K)))/43 ∧
      (L₁:K)=(primitive P₁ (43*(a:K))+primitive W₁ (43*(b:K)))/43 := by
  obtain ⟨x₀,ex₀,rx₀⟩ := normalized_primitive P₀ a
  obtain ⟨x₁,ex₁,rx₁⟩ := normalized_primitive P₁ a
  obtain ⟨y₀,ey₀,ry₀⟩ := normalized_primitive W₀ b
  obtain ⟨y₁,ey₁,ry₁⟩ := normalized_primitive W₁ b
  refine ⟨x₀+y₀,x₁+y₁,?_,?_,?_,?_⟩
  · rw [map_add,rx₀,ry₀,map_mul,map_mul,p₀,w₀,ah,bh]
    decide +kernel
  · rw [map_add,rx₁,ry₁,map_mul,map_mul,p₁,w₁,ah,bh]
    decide +kernel
  · rw [PadicInt.coe_add,ex₀,ey₀,add_div]
  · rw [PadicInt.coe_add,ex₁,ey₁,add_div]

#print axioms normalized_primitive
#print axioms anchor_period_residues

end
end MagicSquares.Witness.EdgeSieve.Edge01SquareDisk

