import MagicSquareResearch.RationalCornerTests

/-! Arithmetic for the elliptic orbit of a fixed coupled-abscissa slope. -/

namespace MagicSquares.Witness.QuarticOrbit
open MagicSquareRationalParameters MagicSquareCircleAxis

def center (x z : ℚ) : ℚ := 2*(1+x^2)*(z^2+x^2)
def difference (x z : ℚ) : ℚ := 8*x^2*z

theorem elliptic_coordinates {x z W : ℚ} (h : W^2=x^4+z^2) :
    (x*W)^2=x^2*((x^2)^2+z^2) := by
  rw [mul_pow,h]
  ring

theorem quartic_of_elliptic {x z Y : ℚ} (hx : x≠0)
    (h : Y^2=x^2*((x^2)^2+z^2)) : (Y/x)^2=x^4+z^2 := by
  rw [div_pow,h]
  field_simp [hx]

theorem seed_coordinates {A B H : ℚ} (h : H^2=A^2+B^2) :
    (B^2*H)^2=(B^2)^3+(A*B)^2*(B^2) := by
  linear_combination B^4*h

theorem recover_forms {x z : ℚ} (h : z≠x) :
    let y := (z+x)/(z-x)
    let M := (1+x^2)*(1+y^2)
    let A := 2*y*(x^2-1)
    let B := 2*x*(y^2-1)
    M*(z-x)^2=center x z ∧
    (M+A)*(z-x)^2=4*x^2*(1+z^2) ∧
    (M-A)*(z-x)^2=4*(x^4+z^2) ∧
    B*(z-x)^2=difference x z := by
  dsimp [center,difference]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [sub_ne_zero.mpr h] <;> ring

theorem torsion_translate {x z : ℚ} (hx : x≠0) :
    center (z/x) z=(z/x^2)^2*center x z ∧
    difference (z/x) z=(z/x^2)^2*difference x z ∧
    (z/x)^4+z^2=(z/x^2)^2*(x^4+z^2) := by
  unfold center difference
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx] <;> ring

theorem pole_center_mod_four (A B m n : ZMod 4)
    (hB : B^2=1) (hm : m^2=1) (hn : n^2=0) :
    ¬ IsSquare (2*(m^2+n^2)*(A^2*n^2+B^2*m^2)) := by
  simp only [hB,hm,hn,mul_zero,add_zero,zero_add,mul_one]
  decide +kernel

def addAffine (k : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  let slope := if p.1=q.1 then (3*p.1^2+k)/(2*p.2) else (q.2-p.2)/(q.1-p.1)
  let X := slope^2-p.1-q.1
  (X,slope*(p.1-X)-p.2)

theorem doubling_x {k X Y : ℚ} (h : Y^2=X*(X^2+k)) (hy : Y≠0) :
    (addAffine k (X,Y) (X,Y)).1=((X^2-k)/(2*Y))^2 := by
  change (if X=X then (3*X^2+k)/(2*Y) else (Y-Y)/(X-X))^2-X-X=((X^2-k)/(2*Y))^2
  rw [if_pos rfl]
  field_simp [hy]
  linear_combination -8*X*h

def point (A B H : ℚ) : ℕ → ℚ × ℚ
  | 0 => (B^2,B^2*H)
  | n+1 => addAffine ((A*B)^2) (point A B H n) (B^2,B^2*H)

def centerAt (A B H : ℚ) (i : ℕ) : ℚ :=
  let t := (point A B H i).1 / B^2
  2*(1+t)*((A/B)^2+t)

def differenceAt (A B H : ℚ) (i : ℕ) : ℚ :=
  8*((point A B H i).1 / B^2)*(A/B)

def TripleFails (C D : ℚ) : Prop :=
  ¬ IsSquare C ∧ ¬ IsSquare (C+D) ∧ ¬ IsSquare (C-D)

set_option maxHeartbeats 0 in
theorem first_orbit : ∀ i : Fin 23,
    TripleFails (centerAt 20 21 29 (i.val+1)) (differenceAt 20 21 29 (i.val+1)) := by
  unfold TripleFails centerAt differenceAt point addAffine
  decide +kernel

set_option maxHeartbeats 0 in
theorem second_orbit : ∀ i : Fin 23,
    TripleFails (centerAt 36 77 85 (i.val+1)) (differenceAt 36 77 85 (i.val+1)) := by
  unfold TripleFails centerAt differenceAt point addAffine
  decide +kernel

theorem third_control :
    let z : ℚ := 20/21
    let x : ℚ := 1343919/1481843
    let q := x^2/z
    0<x ∧ x^2≠1 ∧ x^2≠z^2 ∧
    ((point 20 21 29 2).1=(21:ℚ)^2*x^2) ∧
    IsSquare (x^4+z^2) ∧ IsSquare (1+z^2) ∧
    q.num^2+(q.den:ℤ)^2=58028338062269^2 ∧
    TripleFails (center x z) (difference x z) := by
  unfold point addAffine TripleFails center difference
  decide +kernel

/-- `3P` reduces to finite, nondegenerate square data at 23. -/
theorem regular_reduction_23 :
    let x : ℚ := 1343919/1481843
    let t : ZMod 23 := 13
    let z : ZMod 23 := 13
    let C := 2*(1+t)*(z^2+t)
    let D := 8*t*z
    (x.den:ZMod 23) ≠ 0 ∧
    (x.num:ZMod 23)^2=t*(x.den:ZMod 23)^2 ∧
    t≠0 ∧ t≠1 ∧ t≠z^2 ∧
    C=6^2 ∧ C+D=10^2 ∧ C-D=8^2 ∧
    C≠0 ∧ C+D≠0 ∧ C-D≠0 := by
  decide +kernel

theorem ninth_2adic_data :
    let C := centerAt 36 77 85 8
    let D := differenceAt 36 77 85 8
    let f : Fin 3 → ℚ := ![C/4,(C+D)/4,(C-D)/4]
    ∀ i : Fin 3, ((f i).den:ℤ)%2=1 ∧ (f i).num%8=((f i).den:ℤ)%8 := by
  unfold centerAt differenceAt point addAffine
  decide +kernel

#print axioms elliptic_coordinates
#print axioms quartic_of_elliptic
#print axioms seed_coordinates
#print axioms recover_forms
#print axioms torsion_translate
#print axioms pole_center_mod_four
#print axioms doubling_x
#print axioms first_orbit
#print axioms second_orbit
#print axioms third_control
#print axioms regular_reduction_23
#print axioms ninth_2adic_data

end MagicSquares.Witness.QuarticOrbit
