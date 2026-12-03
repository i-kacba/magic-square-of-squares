import MagicSquareResearch.MixedPairHalf
import MagicSquareResearch.MixedPairParameter

/-! The half-angle condition adds two genus-two quotients to the mixed octic. -/

namespace MagicSquareCenter.MixedPairHalf

open ThreePrimeResidual ThreePrimeResidual.Physical
open SquarefreeDoublePair

/-- The actual positive mixed witness yields the octic and the half-angle
square at the same rational parameter. -/
theorem physical_mixed_positive_curve {e : ℕ} {a b : ℤ} (he : 0<e)
    (w : Fin 4 → GaussianInt) (norm : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|)
    {i j : Fin 4} {A B r t : ℚ}
    (corner : |A|=|(directions a b i:ℚ)/(e:ℚ)^2|)
    (edge : |A+B|=|(directions a b j:ℚ)/(e:ℚ)^2|)
    (circ : CircleTest r t) (high : A^2+2*r*A*(A+B)+(A+B)^2=t^2)
    (square : IsSquare (quartic r)) :
    ∃ u y s : ℚ, u=t/(1+r) ∧ u≠0 ∧ u^2≠1 ∧
      y^2=mixedOctic u ∧ s^2=1+u^2 := by
  obtain ⟨u,y,un,une,R,T,Y⟩ :=
    mixed_positive_curve circ.1 circ.2.1 circ.2.2 square
  have E : t/(1+r)=u := by
    have d : 1+u^2≠0 := by positivity
    rw [R,T]
    field_simp [d]; ring
  have S := (physical_mixed_positive_tangent_square he w norm fit corner edge circ high square).2
  rw [E] at S
  obtain ⟨s,S⟩ := S.exists_sq
  exact ⟨u,y,s,E.symm,un,une,Y,S.symm⟩

def D (x : ℚ) : ℚ := x^4-16*x^3+126*x^2+80*x+1

theorem octic_eq (u : ℚ) : mixedOctic u = D (u^2) := by
  unfold mixedOctic D
  ring

/-- The extra square and the octic can be kept as three square tests on
one abscissa. -/
theorem common_abscissa_iff (x : ℚ) :
    (∃ u y s : ℚ, x=u^2 ∧ y^2=mixedOctic u ∧ s^2=1+u^2) ↔
    IsSquare x ∧ IsSquare (D x) ∧ IsSquare (1+x) := by
  simp only [octic_eq]
  constructor
  · rintro ⟨u,y,s,rfl,Y,S⟩
    exact ⟨⟨u,pow_two _⟩, (isSquare_iff_exists_sq _).mpr ⟨y,Y.symm⟩,
      (isSquare_iff_exists_sq _).mpr ⟨s,S.symm⟩⟩
  · rintro ⟨X,Y,S⟩
    obtain ⟨u,hu⟩ := X.exists_sq
    obtain ⟨y,hy⟩ := Y.exists_sq
    obtain ⟨s,hs⟩ := S.exists_sq
    exact ⟨u,y,s,hu,hu ▸ hy.symm,hu ▸ hs.symm⟩

/-- All three genus-two quotient equations have the same abscissa.
The last two use the new half-angle condition. -/
theorem genus_two_quotients {u y s : ℚ}
    (hy : y^2=mixedOctic u) (hs : s^2=1+u^2) :
    let x := u^2
    (u*y)^2=x*D x ∧ (s*y)^2=(1+x)*D x ∧ (u*s*y)^2=x*(1+x)*D x := by
  dsimp only
  rw [octic_eq] at hy
  simp [mul_pow,hy,hs]

#print axioms physical_mixed_positive_curve
#print axioms common_abscissa_iff
#print axioms genus_two_quotients

end MagicSquareCenter.MixedPairHalf
