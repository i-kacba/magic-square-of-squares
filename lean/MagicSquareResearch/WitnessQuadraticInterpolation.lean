import MagicSquareResearch.RationalCornerTests

/-! Chord arithmetic and a five-square quadratic interpolation control. -/

namespace MagicSquares.Witness.QuadraticInterpolation

theorem determinant_formula (u v du dv : ℚ) :
    (2*u*du)*dv^2-(2*v*dv)*du^2=2*du*dv*(u*dv-v*du) := by ring

theorem chord_factorization {g₀ g₁ g₂ g₃ g₄ u v w : ℚ} (t : ℚ)
    (h₀ : g₀=u^2) (h₁ : g₁=2*u*v)
    (h : (u+v+w)^2=g₀+g₁+g₂+g₃+g₄) :
    g₀+g₁*t+g₂*t^2+g₃*t^3+g₄*t^4-(u+v*t+w*t^2)^2 =
      t^2*(t-1)*((g₄-w^2)*t-(g₂-v^2-2*u*w)) := by
  linear_combination (1-t^3)*h₀+(t-t^3)*h₁-t^3*h

theorem quadratic_norm {F : Type*} [CommRing F] (a b c u v : F) :
    (a+b*u+c*u^2)*(a+b*v+c*v^2) =
      a^2+a*b*(u+v)+a*c*((u+v)^2-2*u*v)+b^2*u*v+b*c*(u*v)*(u+v)+c^2*(u*v)^2 := by
  ring

theorem recover_square_from_norm {N K p a r w : ℚ}
    (h : N^2=K^2*p^2*w^2*r/a^2) (hK : K≠0) (hp : p≠0) (hw : w≠0) (ha : a≠0) :
    IsSquare r := by
  refine (isSquare_iff_exists_sq _).mpr ⟨N*a/(K*p*w),?_⟩
  rw [div_pow]
  field_simp [hK,hp,hw]
  have e := (eq_div_iff (pow_ne_zero 2 ha)).mp h
  linear_combination -e

private def u₀ : ℚ := 2245544224777/13777546001225
private def u₁ : ℚ := 22046590843103/357267616564025
private def v₀ : ℚ := 547347220817/810443882425
private def v₁ : ℚ := 585984934663/21015742150825
private def u (t : ℚ) : ℚ := u₀+(u₁-u₀)*t
private def v (t : ℚ) : ℚ := v₀+(v₁-v₀)*t
private def offsets (t : ℚ) : ℚ × ℚ := ((v t^2-u t^2)/2,1-(u t^2+v t^2)/2)
private def f (t : ℚ) : ℚ := 1-(offsets t).1
private def g (t : ℚ) : ℚ := 1-(offsets t).1+(offsets t).2
private def t₀ : ℚ := 197910508183049641164366494724061233227739583056/64543557551528392780241696170413644289486313925
private def e : ℤ := 219448095675196535452821766979406390584253467345

private def controlGrid : Fin 3 → Fin 3 → ℤ :=
  MagicSquareCenter.grid (e^2) (((e:ℚ)^2*(offsets t₀).1).num) (((e:ℚ)^2*(offsets t₀).2).num)

set_option maxHeartbeats 0 in
theorem control_certificate :
    let P := offsets 0
    let Q := offsets 1
    let R := offsets t₀
    let y := Rat.sqrt (f 1*g 1)
    let y' := Rat.sqrt (f 0*g 0)
    let derivative := v₁*(v₁-v₀)-u₁*(u₁-u₀)
    let b := (derivative*g 1+2*f 1*v₁*(v₁-v₀))/(2*y)
    let a := y'-y-b
    let w := 1-t₀
    let G := controlGrid
    P=(40769373196950879101962296/189820773815870987701500625,
      5760357270139630827953544/7592830952634839508060025) ∧
    Q=(-193407913243882469426878584/127640149845339190546924200625,
      5093900223631195198719536424/5105605993813567621876968025) ∧
    (u₁-u₀)*(v₁-v₀)*(u₀*(v₁-v₀)-v₀*(u₁-u₀))≠0 ∧
    t₀≠0 ∧ t₀≠1 ∧ y≠0 ∧ f t₀*g t₀=(y+b*w+a*w^2)^2 ∧
    IsSquare (f t₀) ∧ IsSquare (g t₀) ∧
    (((e:ℚ)^2*R.1).den=1) ∧ (((e:ℚ)^2*R.2).den=1) ∧
    MagicSquareCenter.Lines G (3*e^2) ∧ (∀ i j, 0<G i j) ∧ Function.Injective2 G ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (G p.1 p.2 : ℚ))).card=5 := by
  unfold MagicSquareCenter.Lines Function.Injective2
  decide +kernel

#print axioms determinant_formula
#print axioms chord_factorization
#print axioms quadratic_norm
#print axioms recover_square_from_norm
#print axioms control_certificate

end MagicSquares.Witness.QuadraticInterpolation
