import MagicSquareResearch.RationalCornerTests

/-! The two Euclidean parameters can be replaced by one split abscissa and one
arithmetic progression of squares at that same abscissa. -/
namespace MagicSquareCoupledAbscissa
open MagicSquareRationalParameters MagicSquareCircleAxis

def center (x z : ℚ) : ℚ := 2*(1+x^2)*(z^2+x^2)

def Conditions (x z : ℚ) : Prop :=
  x ≠ 0 ∧ z ≠ 0 ∧ x^2 ≠ 1 ∧ z^2 ≠ x^2 ∧
  IsSquare (z^2+1) ∧ IsSquare (z^2+x^4) ∧
  IsSquare (center x z) ∧ Pair (center x z) (8*x^2*z)

private theorem drop_square (a k : ℚ) (hk : k ≠ 0) : IsSquare (a*k^2) ↔ IsSquare a :=
  ⟨fun h => by simpa [hk] using h.div (IsSquare.sq k), fun h => h.mul (IsSquare.sq k)⟩

theorem unnormalized (x z : ℚ) :
    Parameters x 1 (z+x) (z-x) ↔ Conditions x z := by
  let A := (x^2-1)*(2*(z+x)*(z-x))
  have a : A=2*(x^2-1)*(z^2-x^2) := by dsimp [A]; ring
  have plus : center x z + A=(z^2+1)*(2*x)^2 := by dsimp [center,A]; ring
  have minus : center x z - A=(z^2+x^4)*2^2 := by dsimp [center,A]; ring
  have e : (x^2+1^2)*((z+x)^2+(z-x)^2)=center x z := by dsimp [center]; ring
  have b : 2*x*1*((z+x)^2-(z-x)^2)=8*x^2*z := by ring
  unfold Parameters Tests
  rw [e,b]
  change A ≠ 0 ∧ 8*x^2*z ≠ 0 ∧ IsSquare (center x z) ∧ Pair (center x z) A ∧
    Pair (center x z) (8*x^2*z) ↔ _
  constructor
  · rintro ⟨ha,hb,m,⟨p,q⟩,s⟩
    rw [a] at ha
    have hx : x≠0 := by rintro rfl; norm_num at hb
    have hz : z≠0 := by rintro rfl; norm_num at hb
    rw [plus,drop_square _ _ (mul_ne_zero (by norm_num) hx)] at p
    rw [minus,drop_square _ _ (by norm_num)] at q
    exact ⟨hx,hz,fun k => ha (by rw [k]; ring),fun k => ha (by rw [k]; ring),p,q,m,s⟩
  · rintro ⟨hx,hz,h1,h2,p,q,m,s⟩
    refine ⟨?_,by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) hz,m,⟨?_,?_⟩,s⟩
    · rw [a]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
    · rw [plus,drop_square _ _ (mul_ne_zero (by norm_num) hx)]
      exact p
    · rw [minus,drop_square _ _ (by norm_num)]
      exact q

theorem fiber_iff (x : ℚ) :
    (∃ y : ℚ, Parameters x 1 y 1) ↔ ∃ z : ℚ, Conditions x z := by
  constructor
  · rintro ⟨y,h⟩
    have hx : x≠0 := by rintro rfl; exact h.2.1 (by ring)
    have hy : y≠1 := by rintro rfl; exact h.2.1 (by ring)
    let z := x*(y+1)/(y-1)
    have k : z-x=2*x/(y-1) := by dsimp [z]; field_simp [sub_ne_zero.mpr hy]; ring
    have d : z-x≠0 := k ▸ div_ne_zero (mul_ne_zero (by norm_num) hx) (sub_ne_zero.mpr hy)
    have eq : (z+x)/(z-x)=y := by
      apply (div_eq_iff d).mpr
      dsimp [z]; field_simp [sub_ne_zero.mpr hy]; ring
    exact ⟨z,(unnormalized x z).mp ((normalize (by norm_num : (1:ℚ)≠0) d).mpr
      (by simpa only [div_one,eq] using h))⟩
  · rintro ⟨z,h⟩
    have d : z-x ≠ 0 := sub_ne_zero.mpr (fun k => h.2.2.2.1 (by rw [k]))
    have q := (normalize (by norm_num : (1:ℚ)≠0) d).mp ((unnormalized x z).mpr h)
    exact ⟨(z+x)/(z-x),by simpa only [div_one] using q⟩

theorem official_iff_coupled_abscissa :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔ ∃ x z : ℚ, Conditions x z := by
  rw [official_iff_two_parameters]
  apply exists_congr
  intro x
  simpa only [Parameters,one_pow,mul_one] using fiber_iff x

#print axioms unnormalized
#print axioms fiber_iff
#print axioms official_iff_coupled_abscissa
end MagicSquareCoupledAbscissa
