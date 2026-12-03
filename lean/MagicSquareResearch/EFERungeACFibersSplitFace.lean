import MagicSquareResearch.EFERungeACFibersReduction
import MagicSquareResearch.EFERungeACSmallCharts

/-! Exact positive x faces for the sixteen transported small Runge functions. -/
namespace ThreePrimeResidual.EFERunge.ACFibers

open EFEPhaseFibers EFERungeBD EFERungeAC

private def face (P : Terms) : List (ℕ × ℤ) :=
  (P.filter fun t => t.1.toNat == 0).map fun t => (t.2.1.toNat,t.2.2)

private def evalFace {R : Type*} [CommRing R] (y : R) (P : List (ℕ × ℤ)) : R :=
  (P.map fun m => (m.2:R)*y^m.1).sum

private theorem eval_at_zero {R : Type*} [CommRing R] (y : R) (P : Terms) :
    nonnegativeEval 0 y P = evalFace y (face P) := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    change (m.2.2:R)*0^m.1.toNat*y^m.2.1.toNat+nonnegativeEval 0 y P = _
    rw [ih]
    by_cases h : m.1.toNat=0 <;> simp [face,evalFace,h]

private def constant (l : ℤ) (P : List (ℕ × ℤ)) : ℤ :=
  (P.map fun m => m.2*l^(m.1/2)).sum

private theorem eval_even {R : Type*} [CommRing R] {y : R} {l : ℤ} (hy : y^2=(l:R))
    (P : List (ℕ × ℤ)) (even : ∀ m ∈ P, m.1%2=0) :
    evalFace y P = (constant l P:R) := by
  induction P with
  | nil => simp [evalFace,constant]
  | cons m P ih =>
    have H := even m (by simp)
    have E : m.1=2*(m.1/2) := by omega
    have pow : y^m.1=(l:R)^(m.1/2) := by
      calc y^m.1 = y^(2*(m.1/2)) := congrArg (fun n : ℕ => y^n) E
        _ = _ := by rw [pow_mul,hy]
    change (m.2:R)*y^m.1+evalFace y P = ((m.2*l^(m.1/2)+constant l P:ℤ):R)
    rw [pow,ih (fun t ht => even t (by simp [ht])),Int.cast_add,Int.cast_mul,Int.cast_pow]

private def xChart (d s t v : Bool) : Terms := multiplyY (charts d s t v .xPositive)

private def lambda (d s v : Bool) : ℤ :=
  if d then (if s=v then -2 else 2) else (if s then 1 else -1)

def squareTarget (d s v : Bool) : ℤ :=
  if d then (if v then -2 else 2) else (if s=v then -4 else 144)

def expectedAntisymmetric (d s v : Bool) : Bool := if d then !s else v

def gaussianSquareTarget (d s v : Bool) : ℤ :=
  if expectedAntisymmetric d s v then -squareTarget d s v else squareTarget d s v

private def lead (d s t v : Bool) : ℤ :=
  ((face (curve d s t v)).map fun m => if m.1=2 then m.2 else 0).sum

private def residueValue (d s t v : Bool) : ℤ :=
  constant (lambda d s v) (face (xChart d s t v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem face_certificate (d s t v : Bool) :
    Nonnegative (curve d s t v) ∧ Nonnegative (xChart d s t v) ∧
    (lead d s t v = 1 ∨ lead d s t v = -1) ∧
    face (curve d s t v) = [(0,-lambda d s v*lead d s t v),(2,lead d s t v)] ∧
    (∀ m ∈ face (xChart d s t v), m.1%2=0) ∧
    lambda d s v * gaussianSquareTarget d s v = residueValue d s t v ^ 2 := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

/-- The order-p² component forces the square of the integral value. -/
theorem square_at_split_component (d s t v : Bool) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pr : p≠r) (po : p%2=1)
    {a c z : G} (na : normZ a=p) (nc : normZ c=r)
    (Fzero : eval (phase a) (phase c) (curve d s t v)=0)
    (Hvalue : eval (phase a) (phase c) (small d s t v)=emb z) :
    ∃ f : G →+* ZMod (p^2), (f z)^2 = (gaussianSquareTarget d s v:ZMod (p^2)) := by
  have nz {w : G} (hw : w≠0) : phase w≠0 :=
    div_ne_zero (emb_ne (pow_ne_zero _ hw)) (emb_ne (pow_ne_zero _ (by simpa using hw)))
  have chart_value : eval (phase a) (phase c) (charts d s t v .xPositive) = emb z := by
    simpa [charts,eval_normalize,eval_multiply _ _ (nz (generator_ne hp na)) (nz (generator_ne hr nc)),Fzero]
      using Hvalue
  obtain ⟨fpos,hpos,head,shape,even,value⟩ := face_certificate d s t v
  obtain ⟨f,y,F,H⟩ := reduce_positive_x hp hr pr po na nc fpos hpos Fzero chart_value
  rw [eval_at_zero,shape] at F
  have Y : y^2 = (lambda d s v:ZMod (p^2)) := by
    rcases head with e|e
    · simp [evalFace,e] at F
      linear_combination F
    · simp [evalFace,e] at F
      linear_combination -F
  change nonnegativeEval 0 y (xChart d s t v) = y*f z at H
  rw [eval_at_zero,eval_even Y _ even] at H
  have square := congrArg (fun z : ZMod (p^2) => z^2) H.symm
  rw [mul_pow,Y] at square
  have scalar := congrArg (fun z : ℤ => (z : ZMod (p^2))) value
  simp only [Int.cast_mul,Int.cast_pow] at scalar
  have unit : IsUnit (lambda d s v:ZMod (p^2)) := by
    have two := EFEExceptional.two_unit hp po
    cases d <;> cases s <;> cases v <;> simp [lambda,two]
  exact ⟨f,unit.mul_right_inj.mp (square.trans scalar.symm)⟩

#print axioms square_at_split_component
end ThreePrimeResidual.EFERunge.ACFibers
