import MagicSquareResearch.RationalCornerTests

/-! Two complete opposed square pairs and an exact two-root elimination. -/

namespace MagicSquares.Witness.CoupledSeedConics

def circleOffset (s : ℚ) : ℚ := 4*s*(1-s^2)/(1+s^2)^2

theorem circle_pair (s : ℚ) :
    1+circleOffset s=((1-s^2+2*s)/(1+s^2))^2 ∧
    1-circleOffset s=((1-s^2-2*s)/(1+s^2))^2 := by
  have hn : (1+s^2:ℚ)≠0 := by positivity
  constructor <;> unfold circleOffset <;> field_simp [hn] <;> ring

theorem swap_parameter {s : ℚ} (hs : 1+s≠0) :
    circleOffset ((1-s)/(1+s))=circleOffset s := by
  have hn : (1+s^2:ℚ)≠0 := by positivity
  have hn' : 1+((1-s)/(1+s))^2 ≠ 0 := by positivity
  unfold circleOffset
  field_simp [hn,hn',hs]
  ring

def middle (a b r f g : ℚ) := r^2+b^2*f-a^2*g

theorem two_roots_iff {a b r f g : ℚ} (ha : a≠0) (hb : b≠0) (hr : r≠0) :
    (∃ x y : ℚ, x^2=f ∧ y^2=g ∧ b*x-a*y=r) ↔
      (middle a b r f g)^2=4*r^2*b^2*f := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have ay : a*y=b*x-r := by linarith
    have e : (b*x-r)^2=a^2*g := by rw [←ay,mul_pow,hy]
    have eq : middle a b r f g = 2*r*b*x := by
      unfold middle
      linear_combination e-b^2*hx
    rw [eq]
    calc
      (2*r*b*x)^2=4*r^2*b^2*x^2 := by ring
      _ = _ := by rw [hx]
  · intro h
    have nz : 2*r*b≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) hb
    let x := middle a b r f g/(2*r*b)
    let y := (b*x-r)/a
    have eqx : (2*r*b)*x=middle a b r f g := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ nz
    have hx : x^2=f := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      calc
        (2*r*b)^2*x^2=((2*r*b)*x)^2 := by ring
        _=middle a b r f g ^2 := by rw [eqx]
        _=4*r^2*b^2*f := h
        _=(2*r*b)^2*f := by ring
    have ay : a*y=b*x-r := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ ha
    have e : (b*x-r)^2=a^2*g := by
      unfold middle at eqx
      linear_combination b^2*hx-eqx
    have hy : y^2=g := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha)
      rw [←mul_pow,ay,e]
    exact ⟨x,y,hx,hy,by linarith⟩

theorem two_roots_zero_middle {a b f g : ℚ} (ha : a≠0) :
    (∃ x y : ℚ, x^2=f ∧ y^2=g ∧ b*x-a*y=0) ↔
      IsSquare f ∧ b^2*f=a^2*g := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨(isSquare_iff_exists_sq _).mpr ⟨x,hx.symm⟩,?_⟩
    have eq : b*x=a*y := sub_eq_zero.mp h
    rw [←hx,←hy,←mul_pow,←mul_pow,eq]
  · rintro ⟨hf,h⟩
    obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hf
    let y := b*x/a
    have eq : a*y=b*x := by rw [mul_comm]; exact div_mul_cancel₀ _ ha
    refine ⟨x,y,hx.symm,?_,sub_eq_zero.mpr eq.symm⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [←mul_pow,eq,mul_pow,←hx,h]

theorem shared_correction {a b u v f g : ℚ} (ha : a≠0) (hb : b≠0)
    (hr : b*u-a*v≠0) :
    (∃ l : ℚ, (u+a*l)^2=f ∧ (v+b*l)^2=g) ↔
      (middle a b (b*u-a*v) f g)^2=4*(b*u-a*v)^2*b^2*f := by
  rw [←two_roots_iff ha hb hr]
  constructor
  · rintro ⟨l,hf,hg⟩
    exact ⟨u+a*l,v+b*l,hf,hg,by ring⟩
  · rintro ⟨x,y,hx,hy,h⟩
    let l := (x-u)/a
    have al : a*l=x-u := by rw [mul_comm]; exact div_mul_cancel₀ _ ha
    have xeq : u+a*l=x := by linarith
    have yeq : v+b*l=y := by
      apply mul_left_cancel₀ ha
      linear_combination h+b*al
    exact ⟨l,by rw [xeq,hx],by rw [yeq,hy]⟩

/- Residue of the primitive eliminant for recipe 4, the unexchanged chart,
contact order one and correction ratio one. The list is in descending order. -/
private def controlCoefficients : List (ZMod 31) :=
  [3,15,9,23,5,24,1,19,2,29,0,24,1,22,1,18,22]

theorem control_no_projective_root_mod31 :
    controlCoefficients.head! ≠ 0 ∧
      ∀ t : ZMod 31, controlCoefficients.foldl (fun v c => v*t+c) 0 ≠ 0 := by
  decide +kernel

private def collisionOffset : ℚ :=
  864255162216214501331383617304247783784/89762550549082603732018391680032029743225

private def collisionGrid : Fin 3 → Fin 3 → ℚ :=
  ![![1+collisionOffset,1-2*collisionOffset,1+collisionOffset],![1,1,1],
    ![1-collisionOffset,1+2*collisionOffset,1-collisionOffset]]

theorem positive_seven_collision :
    (∀ i j, 0<collisionGrid i j) ∧ ¬Function.Injective2 collisionGrid ∧
    (∀ i, ∑ j, collisionGrid i j=3) ∧ (∀ j, ∑ i, collisionGrid i j=3) ∧
    collisionGrid 0 0+collisionGrid 1 1+collisionGrid 2 2=3 ∧
    collisionGrid 0 2+collisionGrid 1 1+collisionGrid 2 0=3 ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (collisionGrid p.1 p.2))).card=7 := by
  unfold Function.Injective2
  decide +kernel

#print axioms circle_pair
#print axioms swap_parameter
#print axioms two_roots_iff
#print axioms two_roots_zero_middle
#print axioms shared_correction
#print axioms control_no_projective_root_mod31
#print axioms positive_seven_collision

end MagicSquares.Witness.CoupledSeedConics
