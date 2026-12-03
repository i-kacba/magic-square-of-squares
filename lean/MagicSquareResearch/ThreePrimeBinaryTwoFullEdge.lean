import MagicSquareResearch.ThreePrimeBinaryComparison

/-! Elimination of the two integer alignments for 0000/0011/01*0 (Schwarz §15). -/
namespace ThreePrimeResidual.Physical.Binary
open Complex

/-- After normalization the second alignment admits both signs of four. -/
theorem ff_edge_phase {P Q t : ℂ} (qt : Q≠0) (circ : t*star t=1)
    (off : t.im≠0) (s k : ℤ) (hs : s=1 ∨ s= -1) (hk : k=4 ∨ k= -4)
    (a : 2*t*star P=2*Q+(s:ℂ)*star Q*(t-1))
    (a' : 2*P=(s:ℂ)*Q+t*(2*star Q-(s:ℂ)*Q))
    (b : star P*(1+t)+2*P*t=(k:ℂ)*star Q) : False := by
  let A (t : ℂ) := 2*(1+t+(s:ℂ)*t^2-(s:ℂ)*t^3)
  let B (t : ℂ) := -(s:ℂ)-2*(k:ℂ)*t+(s:ℂ)*t^2+4*t^3
  have E : A t*Q= -(B t*star Q) := by
    dsimp only [A,B]
    generalize H : star Q = q at a a' b ⊢
    generalize J : star P = p at a b
    linear_combination 2*t*b-(1+t)*a-2*t^2*a'
  have conjE := congrArg star E
  simp only [star_mul,star_neg,star_star] at conjE
  have NE : A t*star (A t)=B t*star (B t) := by
    apply mul_right_cancel₀ (mul_ne_zero qt (star_ne_zero.mpr qt) : Q*star Q≠0)
    linear_combination star (A t)*star Q*E-B t*star Q*conjE
  have nz : t≠0 := by intro h; rw [h,zero_mul] at circ; exact zero_ne_one circ
  have inv : star t=t⁻¹ := by apply mul_left_cancel₀ nz; simpa [nz] using circ
  have barA : star (A t)=A t⁻¹ := by simp [A,star_add,star_sub,star_mul,star_pow,inv] <;> ring
  have barB : star (B t)=B t⁻¹ := by simp [B,star_add,star_sub,star_mul,star_pow,inv] <;> ring
  rw [barA,barB] at NE
  have F : (1+8*(k:ℂ))*(t+t⁻¹)^2=4*((k:ℂ)^2+4*(k:ℂ)+1) := by
    dsimp [A,B] at NE
    rcases hs with rfl|rfl <;> norm_num at NE ⊢ <;>
      field_simp [nz] at NE ⊢ <;> first | linear_combination -NE | linear_combination NE |
      (apply mul_left_cancel₀ nz; first | linear_combination NE | linear_combination -NE)
  have real : t+t⁻¹=((2*t.re:ℝ):ℂ) := by
    rw [←inv]
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,two_mul]
  have U : t.re^2+t.im^2=1 := by
    have H := congrArg Complex.re circ
    simpa [Complex.mul_re,Complex.conj_re,Complex.conj_im,pow_two] using H
  rw [real] at F
  rcases hk with rfl|rfl <;> norm_num at F
  all_goals have R := congrArg Complex.re F
  all_goals norm_num [Complex.mul_re,Complex.add_re,pow_two] at R
  all_goals nlinarith only [R,U,sq_pos_of_ne_zero off,sq_nonneg t.re]

#print axioms ff_edge_phase
end ThreePrimeResidual.Physical.Binary
