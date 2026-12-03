import Mathlib.Tactic

/-! Scale selection for halving a degree-two Mumford divisor on the mixed quintic. -/
namespace MagicSquareCenter.MixedKummerHalving

/-- In the quadratic algebra with w²=c, suppose R²=kV² and V is a unit.
The ratio R/V is either rational or a rational multiple of w. This also covers
the split algebra where the two rational branch signs can differ. -/
theorem choose_quadratic_scale {c k r₀ r₁ v₀ v₁ : ℚ} (kn : k≠0)
    (vn : v₀^2-c*v₁^2≠0)
    (constant : r₀^2+c*r₁^2=k*(v₀^2+c*v₁^2))
    (linear : 2*r₀*r₁=k*(2*v₀*v₁)) :
    ∃ q : ℚ, q≠0 ∧
      ((k=q^2 ∧ r₀=q*v₀ ∧ r₁=q*v₁) ∨
       (k=c*q^2 ∧ r₀=c*q*v₁ ∧ r₁=q*v₀)) := by
  let d := v₀^2-c*v₁^2
  let a := r₀*v₀-c*r₁*v₁
  let b := r₁*v₀-r₀*v₁
  have ab : 2*a*b=0 := by
    dsimp [a,b]
    linear_combination (v₀^2+c*v₁^2)*linear-2*v₀*v₁*constant
  have sq : a^2+c*b^2=k*d^2 := by
    dsimp [a,b,d]
    linear_combination (v₀^2+c*v₁^2)*constant-2*c*v₀*v₁*linear
  have x : a*v₀+c*b*v₁=r₀*d := by dsimp [a,b,d]; ring
  have y : a*v₁+b*v₀=r₁*d := by dsimp [a,b,d]; ring
  have dn : d≠0 := vn
  rcases mul_eq_zero.mp ab with h|hb
  · have ha : a=0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [ha] at sq x y
    have bn : b≠0 := by
      intro hz
      rw [hz] at sq
      exact (mul_ne_zero kn (pow_ne_zero 2 dn)) (by simpa using sq.symm)
    refine ⟨b/d,div_ne_zero bn dn,Or.inr ⟨?_,?_,?_⟩⟩ <;> field_simp [dn]
    · linear_combination -sq
    · linear_combination -x
    · linear_combination -y
  · rw [hb] at sq x y
    have an : a≠0 := by
      intro hz
      rw [hz] at sq
      exact (mul_ne_zero kn (pow_ne_zero 2 dn)) (by simpa using sq.symm)
    refine ⟨a/d,div_ne_zero an dn,Or.inl ⟨?_,?_,?_⟩⟩ <;> field_simp [dn]
    · linear_combination -sq
    · linear_combination -x
    · linear_combination -y

/-- Replacing a Laurent representative by its quotient by w+z multiplies
its norm by 1/c on z²=u, with w²-u=c. -/
theorem shift_norm {F : Type*} [Field F] {w u c : F} (cn : c≠0) (chart : w^2-u=c)
    (R S : F) : ((w*R-u*S)/c)^2-u*((w*S-R)/c)^2=(R^2-u*S^2)/c := by
  field_simp [cn]
  linear_combination (R^2-u*S^2)*chart

#print axioms choose_quadratic_scale
#print axioms shift_norm
end MagicSquareCenter.MixedKummerHalving
