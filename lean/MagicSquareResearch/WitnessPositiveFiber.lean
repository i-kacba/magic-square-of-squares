import MagicSquareResearch.WitnessOffsetRatio

/-! Arithmetic checks for a positive-rank fixed-offset quotient. -/

namespace MagicSquares.Witness.PositiveFiber
open OffsetRatio (denominator numerator)

/-- An eligible primitive first triangle has opposite-parity Euclidean
parameters. In that case its hypotenuse is `m²+n²`. For square
hypotenuse, the two prescribed corner squares force square abscissa. -/
theorem square_abscissa_required {X Y z w m n : ℚ}
    (h : Y^2=X*(X-1)*(X-z^2)) (hw : w^2=1-z^2)
    (ht : m*Y=w*X*n) (hn : n≠0) (hd : denominator X z≠0)
    (hH : IsSquare (m^2+n^2)) (hD : IsSquare (denominator X z)) : IsSquare X := by
  have e : X*denominator X z=Y^2+(w*X)^2 := by
    unfold denominator
    linear_combination -h-X^2*hw
  have et := congrArg (fun q : ℚ => q^2) ht
  change (m*Y)^2=(w*X*n)^2 at et
  have eq : X*(denominator X z*n^2)=Y^2*(m^2+n^2) := by
    linear_combination n^2*e-et
  rw [(eq_div_iff (mul_ne_zero hd (pow_ne_zero _ hn))).mpr eq]
  exact ((show IsSquare (Y^2) from ⟨Y,pow_two _⟩).mul hH).div
    (hD.mul (show IsSquare (n^2) from ⟨n,pow_two _⟩))

/-- The abscissa of `2P` determines the squares of the recovered legs.
This permits one representative per coset of the rational 2-torsion. -/
theorem double_recovers_leg_squares {X Y z : ℚ}
    (h : Y^2=X*(X-1)*(X-z^2)) (hy : Y≠0) :
    let U := (X^2-z^2)^2/(4*Y^2)
    U-1=(numerator X z/(2*Y))^2 ∧ U-z^2=(denominator X z/(2*Y))^2 := by
  dsimp only
  have hy2 : (2*Y)^2≠0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hy)
  have e : 4*Y^2=(2*Y)^2 := by ring
  rw [e]
  have clear (a b : ℚ) :
      ((X^2-z^2)^2/(2*Y)^2-a=(b/(2*Y))^2) ↔
        (X^2-z^2)^2-a*(2*Y)^2=b^2 := by
    rw [div_pow,eq_div_iff hy2,sub_mul,div_mul_cancel₀ _ hy2]
  constructor
  · apply (clear 1 _).mpr
    unfold numerator
    linear_combination -4*h
  · apply (clear (z^2) _).mpr
    unfold denominator
    linear_combination -4*z^2*h

theorem four_shifted_squares {X Y z w : ℚ}
    (h : Y^2=X*(X-1)*(X-z^2)) (hw : w^2=1-z^2) (hx : X≠0)
    (hX : IsSquare X) (hD : IsSquare (denominator X z)) :
    let r := (Y/X)^2
    IsSquare r ∧ IsSquare (r+(1-z)^2) ∧ IsSquare (r+w^2) ∧
    IsSquare (r+(1+z)^2) := by
  dsimp only
  have e₀ : (Y/X)^2+(1-z)^2=(X-z)^2/X := by
    field_simp [hx]
    linear_combination h
  have e₁ : (Y/X)^2+w^2=denominator X z/X := by
    field_simp [hx]
    unfold denominator
    linear_combination h+X^2*hw
  have e₂ : (Y/X)^2+(1+z)^2=(X+z)^2/X := by
    field_simp [hx]
    linear_combination h
  rw [e₀,e₁,e₂]
  exact ⟨⟨Y/X,pow_two _⟩,(show IsSquare ((X-z)^2) from ⟨X-z,pow_two _⟩).div hX,
    hD.div hX,(show IsSquare ((X+z)^2) from ⟨X+z,pow_two _⟩).div hX⟩

def z : ℚ := 2184/7225
def w : ℚ := 6887/7225

def onCurve (p : ℚ × ℚ) : Prop := p.2^2=p.1*(p.1-1)*(p.1-z^2)

def seed : ℚ × ℚ :=
  (50851423909827450/57501889/7225^2, 11093503971748568409953550/436036824287/7225^3)

def shift : ℚ × ℚ := (1+w,w*(1+w))

/-- All sums in the tested orbit are finite, so an affine formula suffices. -/
def add (p q : ℚ × ℚ) : ℚ × ℚ :=
  let slope := if p.1=q.1 then (3*p.1^2-2*(1+z^2)*p.1+z^2)/(2*p.2)
               else (q.2-p.2)/(q.1-p.1)
  let X := slope^2+1+z^2-p.1-q.1
  (X,-p.2-slope*(X-p.1))

def multiple : ℕ → ℚ × ℚ
  | 0 => seed
  | n+1 => add (multiple n) seed

def representative (i : Fin 8) (b : Bool) : ℚ × ℚ :=
  if b then add (multiple i.val) shift else multiple i.val

theorem seed_checks :
    z^2+w^2=1 ∧ 1+z=(97/85)^2 ∧ 1-z=(71/85)^2 ∧
    onCurve seed ∧ onCurve shift ∧ add shift shift=(1,0) ∧
    1+w=2*(84/85)^2 ∧ 1-w=2*(13/85)^2 ∧
    (9*7225^2*(add seed seed).1-3*((2184:ℚ)^2+7225^2)).den ≠ 1 ∧
    ¬ IsSquare seed.1 ∧ ¬ IsSquare (2*seed.1) := by
  unfold seed shift onCurve add z w
  decide +kernel

set_option maxHeartbeats 0 in
theorem orbit_excludes_D : ∀ i : Fin 8, ∀ b : Bool,
    ¬ IsSquare (denominator (representative i b).1 z) := by
  unfold representative multiple seed shift add denominator z w
  decide +kernel

set_option maxHeartbeats 0 in
theorem orbit_remaining_tests : ∀ i : Fin 8, ∀ b : Bool,
    let p := representative i b
    let D := denominator p.1 z
    let x := |numerator p.1 z / D|
    let y := |2*w*p.2/D|
    let u := x*z
    let v := y*w
    onCurve p ∧ x^2+y^2=1 ∧
    0<u ∧ 0<v ∧ u+v<1 ∧ u≠v ∧ u≠2*v ∧ v≠2*u ∧
    (x.num%2=1 ↔ (if b then i.val%2=0 else i.val%2=1)) ∧
    ¬ IsSquare (x.den:ℚ) ∧
    ¬ IsSquare (1+v) ∧ ¬ IsSquare (1-v) := by
  unfold representative multiple seed shift onCurve add denominator numerator z w
  decide +kernel

theorem noncollision_control :
    let p := add seed shift
    let D := denominator p.1 z
    let x := |numerator p.1 z / D|
    let y := |2*w*p.2/D|
    let u := x*z
    let v := y*w
    x=201438886856713629/428384365868958629 ∧
    y=378068168169283900/428384365868958629 ∧
    onCurve p ∧ x^2+y^2=1 ∧ x.num%2=1 ∧
    0<u ∧ 0<v ∧ u+v<1 ∧ u≠v ∧ u≠2*v ∧ v≠2*u ∧
    ¬ IsSquare (x.den:ℚ) ∧ ¬ IsSquare D ∧
    ¬ IsSquare (1+v) ∧ ¬ IsSquare (1-v) := by
  unfold seed shift onCurve add denominator numerator z w
  decide +kernel

#print axioms square_abscissa_required
#print axioms double_recovers_leg_squares
#print axioms four_shifted_squares
#print axioms seed_checks
#print axioms orbit_excludes_D
#print axioms orbit_remaining_tests
#print axioms noncollision_control

end MagicSquares.Witness.PositiveFiber
