import MagicSquareResearch.EdgeEdgeCharacter
import MagicSquareResearch.NoncongruentAxisFermat

/-! Doubling the corner of the edge-edge-corner progression. -/
namespace GlobalQuartet.EdgeEdgeProgression

theorem phase_mul (x c y d : ℚ) :
    phase x c * phase y d = phase (x*y-c*d) (x*d+c*y) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phase_re,phase_im]

theorem phase_sq (x c : ℚ) : (phase x c)^2=phase (x^2-c^2) (2*x*c) := by
  rw [pow_two,phase_mul]
  congr 1 <;> ring

theorem half_of_representative {U : ℂˣ} {x c : ℚ} (h : RationalHalf (U:ℂ))
    (rep : (U:ℂ)=phase x c ∨ (U:ℂ)= -phase x c) : RationalHalf (phase x c) := by
  rcases rep with rep|rep
  · simpa only [rep] using h
  · simpa only [rep,neg_neg] using h.neg

theorem half_coordinates {x c : ℚ} (h : RationalHalf (phase x c)) :
    ∃ r s : ℚ, r^2+s^2=1 ∧ x=r^2-s^2 ∧ c=2*r*s := by
  obtain ⟨r,s,n,e⟩ := h
  rw [phase_sq] at e
  have R := congrArg Complex.re e
  have I := congrArg Complex.im e
  simp only [phase_re] at R
  simp only [phase_im] at I
  exact ⟨r,s,n,by exact_mod_cast R,by exact_mod_cast I⟩

theorem sum_ne_zero {c d : ℚ} (distinct : |c|≠|d|) : c+d≠0 := by
  intro E
  exact distinct (by rw [show c= -d by linarith only [E],abs_neg])

private theorem corner_arithmetic {x y z w R : ℚ} (hu : x^2+y^2=1) (hv : z^2+w^2=1)
    (distinct : |2*x*y|≠|2*z*w|)
    (unit : R^2+((2*x*y+2*z*w)/2)^2=1)
    (eq : |(x*z-y*w)^2-(x*w+y*z)^2|=|R^2-((2*x*y+2*z*w)/2)^2|) : False := by
  let mr := x*z-y*w
  let mi := x*w+y*z
  let nr := x*z+y*w
  let ni := y*z-x*w
  have M : mr^2+mi^2=1 := by dsimp [mr,mi]; linear_combination (z^2+w^2)*hu+hv
  have N : nr^2+ni^2=1 := by dsimp [nr,ni]; linear_combination (z^2+w^2)*hu+hv
  have avg : (2*x*y+2*z*w)/2=mi*nr := by
    dsimp [mi,nr]
    linear_combination -z*w*hu-x*y*hv
  have D : mi*nr≠0 := by rw [←avg]; exact div_ne_zero (sum_ne_zero distinct) (by decide)
  have diff : 2*mr*ni=2*x*y-2*z*w := by
    dsimp [mr,ni]
    linear_combination 2*x*y*hv-2*z*w*hu
  change |mr^2-mi^2|=|R^2-((2*x*y+2*z*w)/2)^2| at eq
  rw [avg] at eq unit
  rcases abs_eq_abs.mp eq with E|E
  · have S : (mi*nr)^2=mi^2 := by nlinarith only [E,M,unit]
    have nr1 : nr^2=1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero_iff.mp D).1)
      simpa only [mul_pow,mul_one] using S
    have ni0 : ni=0 := by
      by_contra ne
      nlinarith only [N,nr1,sq_pos_of_ne_zero ne]
    rw [ni0] at diff
    exact distinct (congrArg abs (by linarith only [diff]))
  · have S : (mi*nr)^2=mr^2 := by nlinarith only [E,M,unit]
    apply MagicSquareNoncongruentAxis.no_square_progression (m:=mi^2) D
    · exact IsSquare.sq mi
    · apply (isSquare_iff_exists_sq _).mpr
      exact ⟨mi*ni,by rw [mul_pow,mul_pow]; linear_combination -mi^2*N⟩
    · rw [S,add_comm, M]
      simpa only [one_pow] using (IsSquare.sq (1:ℚ))

/-- Both signs are excluded when the doubled phase is the corner. -/
theorem corner_squared {U V W : ℂˣ} {c d : ℚ}
    (u : Projects U c) (v : Projects V d) (w : Projects W ((c+d)/2))
    (hu : RationalHalf (U:ℂ)) (hv : RationalHalf (V:ℂ))
    (distinct : |c|≠|d|) : U*V≠W^2 ∧ U*V≠ -(W^2) := by
  suffices no : ¬(U*V=W^2 ∨ U*V= -(W^2)) by
    exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩
  intro E
  have absre : |((U*V:ℂˣ):ℂ).re|=|((W^2:ℂˣ):ℂ).re| := by
    rcases E with E|E <;> simp [E]
  obtain ⟨X,_,ue⟩ := u
  obtain ⟨Y,_,ve⟩ := v
  obtain ⟨R,Rn,we⟩ := w
  obtain ⟨x,y,xn,XX,C⟩ := half_coordinates (half_of_representative hu ue)
  obtain ⟨z,w,zn,YY,D⟩ := half_coordinates (half_of_representative hv ve)
  have mul : phase X c*phase Y d=(phase (x*z-y*w) (x*w+y*z))^2 := by
    rw [XX,C,YY,D,←phase_sq,←phase_sq,←mul_pow,phase_mul]
  have H : |(x*z-y*w)^2-(x*w+y*z)^2|=|R^2-((c+d)/2)^2| := by
    rcases ue with ue|ue <;> rcases ve with ve|ve <;> rcases we with we|we <;>
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,ue,ve,we,
        neg_mul,mul_neg,neg_neg,neg_sq,Complex.neg_re,abs_neg,mul,phase_sq,phase_re,
        ←Rat.cast_abs] at absre <;> exact_mod_cast absre
  rw [C,D] at distinct Rn H
  exact corner_arithmetic xn zn distinct Rn H

#print axioms corner_squared
end GlobalQuartet.EdgeEdgeProgression
