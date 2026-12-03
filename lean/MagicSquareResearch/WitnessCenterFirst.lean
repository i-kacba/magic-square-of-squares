import MagicSquareResearch.RationalCornerTests

/-! Arithmetic for the fixed-first-parameter fibers with square center. -/

namespace MagicSquares.Witness.CenterFirst

def center (x z : ℚ) : ℚ := 2*(1+x^2)*(z^2+x^2)
def difference (x z : ℚ) : ℚ := 8*x^2*z

theorem center_cover {x z s : ℚ} (hs : s^2=1+x^2) (hne : s≠0) :
    (∃ v : ℚ, v^2=center x z) ↔ ∃ r : ℚ, 2*r^2=z^2+x^2 := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v/(2*s),?_⟩
    unfold center at hv
    have e : v^2=2*s^2*(z^2+x^2) := by simpa [hs] using hv
    rw [div_pow,e]
    field_simp [hne] <;> ring
  · rintro ⟨r,hr⟩
    refine ⟨2*s*r,?_⟩
    unfold center
    linear_combination 2*s^2*hr+2*(z^2+x^2)*hs

theorem to_curve {x z u r : ℚ} (hu : u^2=z^2+1) (hr : 2*r^2=z^2+x^2) :
    (4*z*u*r)^2=(2*z^2)*(2*z^2+2)*(2*z^2+2*x^2) := by
  calc
    (4*z*u*r)^2=16*z^2*u^2*r^2 := by ring
    _=(2*z^2)*(2*z^2+2)*(2*z^2+2*x^2) := by
      rw [hu]
      linear_combination 8*z^2*(z^2+1)*hr

theorem from_curve {x z u r X Y : ℚ} (h : Y^2=X*(X+2)*(X+2*x^2))
    (hz : X=2*z^2) (hu : X+2=2*u^2) (hr : X+2*x^2=4*r^2) :
    u^2=z^2+1 ∧ 2*r^2=z^2+x^2 ∧ Y^2=(4*z*u*r)^2 := by
  have e₁ : u^2=z^2+1 := by linear_combination (hz-hu)/2
  have e₂ : 2*r^2=z^2+x^2 := by linear_combination (hz-hr)/2
  refine ⟨e₁,e₂,?_⟩
  rw [h,hz]
  exact (to_curve e₁ e₂).symm

theorem seed_coordinates {A B H : ℚ} (h : H^2=A^2+B^2) :
    (4*A^2*H)^2=(2*A^2)*(2*A^2+2*A^2)*(2*A^2+2*B^2) := by
  linear_combination 16*A^4*h

def addAffine (a b : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  let slope := if p.1=q.1 then (3*p.1^2+2*a*p.1+b)/(2*p.2)
               else (q.2-p.2)/(q.1-p.1)
  let X := slope^2-a-p.1-q.1
  (X,slope*(p.1-X)-p.2)

theorem doubling_x {a b X Y : ℚ} (h : Y^2=X*(X^2+a*X+b)) (hy : Y≠0) :
    (addAffine a b (X,Y) (X,Y)).1=((X^2-b)/(2*Y))^2 := by
  change (if X=X then (3*X^2+2*a*X+b)/(2*Y) else (Y-Y)/(X-X))^2-a-X-X=
    ((X^2-b)/(2*Y))^2
  rw [if_pos rfl]
  field_simp [hy]
  linear_combination (-4*(a+2*X))*h

def coeffA (A B : ℚ) : ℚ := 2*(A^2+B^2)
def coeffB (A B : ℚ) : ℚ := 4*A^2*B^2
def seed (A H : ℚ) : ℚ × ℚ := (2*A^2,4*A^2*H)

def oddMultiple (A B H : ℚ) : ℕ → ℚ × ℚ
  | 0 => seed A H
  | i+1 => addAffine (coeffA A B) (coeffB A B) (oddMultiple A B H i)
      (addAffine (coeffA A B) (coeffB A B) (seed A H) (seed A H))

private def fibers : Fin 3 → ℚ × ℚ × ℚ :=
  ![(52,165,173),(88,105,137),(60,221,229)]

theorem seed_inputs : ∀ i : Fin 3,
    let (A,B,H) := fibers i
    let T := (addAffine (coeffA A B) (coeffB A B) (seed A H) (seed A H)).1
    H^2=A^2+B^2 ∧ 0<A ∧ A<B ∧
    T=(B^2-A^2)^2/(4*H^2) ∧ (9*T+3*coeffA A B).den%2=0 := by
  unfold fibers coeffA coeffB seed addAffine
  decide +kernel

set_option maxHeartbeats 0 in
theorem finite_range : ∀ i : Fin 3, ∀ j : Fin 11,
    let (A,B,H) := fibers i
    let T := (oddMultiple A B H (j.val+1)).1
    let x := A/B
    let z := Rat.sqrt (T/(2*B^2))
    let C := center x z
    let D := difference x z
    let F := 2*(x^2-1)*(z^2-x^2)
    0 < z ∧ z≠x ∧ T=2*B^2*z^2 ∧ z.num^2+(z.den:ℤ)^2>(2:ℤ)^40 ∧
    0 < |F| ∧ 0 < D ∧ |F|+D < C ∧ |F|≠D ∧ |F|≠2*D ∧ D≠2*|F| ∧
    IsSquare C ∧ IsSquare (1+z^2) ∧
    ¬ IsSquare (z^2+x^4) ∧ ¬ IsSquare (C+D) ∧ ¬ IsSquare (C-D) := by
  unfold fibers oddMultiple coeffA coeffB seed addAffine center difference
  decide +kernel

def bestGrid : Fin 3 → Fin 3 → ℤ :=
  ![![35578447075058966306449,5085447114854445004561,72852178187424154664665],
    ![75112421904811043683441,37838690792445855325225,564959680080666967009],
    ![2825203397467555985785,70591934470037265645889,40098934509832744344001]]

theorem best_control :
    let x : ℚ := 88/105
    let z : ℚ := 144730153832/120961273335
    let y := (z+x)/(z-x)
    let m := x.num
    let n : ℤ := x.den
    let r := y.num
    let s : ℤ := y.den
    let M := (m^2+n^2)*(r^2+s^2)
    let A := 2*r*s*(m^2-n^2)
    let D := 2*m*n*(r^2-s^2)
    (oddMultiple 88 105 137 1).1=2*105^2*z^2 ∧
    z.num^2+(z.den:ℤ)^2=188622498857^2 ∧ y=1398336483/246324356 ∧
    (∀ i j, bestGrid i j=MagicSquareCenter.grid M A D i j) ∧
    MagicSquareCenter.Lines bestGrid 113516072377337565975675 ∧
    (∀ i j, 0<bestGrid i j) ∧ Function.Injective2 bestGrid ∧
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => IsSquare (bestGrid p.1 p.2 : ℚ))).card=6 := by
  unfold oddMultiple coeffA coeffB seed addAffine bestGrid MagicSquareCenter.grid
    MagicSquareCenter.Lines Function.Injective2
  decide +kernel

#print axioms center_cover
#print axioms to_curve
#print axioms from_curve
#print axioms seed_coordinates
#print axioms doubling_x
#print axioms seed_inputs
#print axioms finite_range
#print axioms best_control

end MagicSquares.Witness.CenterFirst
