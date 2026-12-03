import MagicSquareResearch.EFEPhaseBoundary

namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus

abbrev Term := ℤ × ℤ × ℤ
abbrev Terms := List Term

def termEval {K : Type*} [Field K] (x y : K) (m : Term) : K :=
  (m.2.2 : K) * x ^ m.1 * y ^ m.2.1

def eval {K : Type*} [Field K] (x y : K) (P : Terms) : K :=
  (P.map (termEval x y)).sum

def insertTerm (m : Term) : Terms → Terms
  | [] => if m.2.2 = 0 then [] else [m]
  | n :: ns =>
      if m.1 = n.1 ∧ m.2.1 = n.2.1 then
        let c := m.2.2 + n.2.2
        if c = 0 then ns else (m.1, m.2.1, c) :: ns
      else n :: insertTerm m ns

def normalize (P : Terms) : Terms := P.foldr insertTerm []

def neg (P : Terms) : Terms := P.map fun m => (m.1, m.2.1, -m.2.2)

def multiply (P Q : Terms) : Terms :=
  P.flatMap fun m => Q.map fun n => (m.1 + n.1, m.2.1 + n.2.1, m.2.2 * n.2.2)

section Eval
variable {K : Type*} [Field K] (x y : K)

@[simp] theorem eval_nil : eval x y [] = 0 := rfl

@[simp] theorem eval_cons (m : Term) (P : Terms) :
    eval x y (m :: P) = termEval x y m + eval x y P := rfl

@[simp] theorem eval_append (P Q : Terms) :
    eval x y (P ++ Q) = eval x y P + eval x y Q := by
  simp [eval]

private theorem eval_insert (m : Term) (P : Terms) :
    eval x y (insertTerm m P) = termEval x y m + eval x y P := by
  induction P with
  | nil =>
      by_cases h : m.2.2 = 0 <;> simp [insertTerm, h, termEval]
  | cons n ns ih =>
      by_cases h : m.1 = n.1 ∧ m.2.1 = n.2.1
      · by_cases c : m.2.2 + n.2.2 = 0
        · have e := congrArg (Int.castRingHom K) c
          simp only [map_add, map_zero] at e
          change (m.2.2 : K) + (n.2.2 : K) = 0 at e
          rw [insertTerm, if_pos h, if_pos c]
          simp only [eval_cons, termEval, h.1, h.2]
          linear_combination -(x^n.1*y^n.2.1)*e
        · rw [insertTerm, if_pos h, if_neg c]
          simp only [eval_cons, termEval, h.1, h.2, Int.cast_add]
          ring
      · simp only [insertTerm, if_neg h, eval_cons, ih]
        abel

theorem eval_normalize (P : Terms) : eval x y (normalize P) = eval x y P := by
  induction P with
  | nil => rfl
  | cons m ms ih =>
      change eval x y (insertTerm m (normalize ms)) = eval x y (m :: ms)
      simp [eval_insert, ih]

@[simp] theorem eval_neg (P : Terms) : eval x y (neg P) = -eval x y P := by
  induction P with
  | nil => simp [neg]
  | cons m ms ih =>
      change termEval x y (m.1,m.2.1,-m.2.2) + eval x y (neg ms) = -eval x y (m :: ms)
      simp [termEval, ih, add_comm]

@[simp] theorem eval_multiply (hx : x ≠ 0) (hy : y ≠ 0) (P Q : Terms) :
    eval x y (multiply P Q) = eval x y P * eval x y Q := by
  have one (m : Term) (L : Terms) :
      eval x y (L.map fun n => (m.1+n.1,m.2.1+n.2.1,m.2.2*n.2.2)) =
        termEval x y m * eval x y L := by
    induction L with
    | nil => simp
    | cons n ns ih =>
        simp only [List.map_cons, eval_cons, ih, termEval, Int.cast_mul, zpow_add₀ hx, zpow_add₀ hy]
        ring
  induction P with
  | nil => simp [multiply]
  | cons m ms ih =>
      change eval x y ((Q.map fun n => (m.1+n.1,m.2.1+n.2.1,m.2.2*n.2.2)) ++
        multiply ms Q) = eval x y (m :: ms) * eval x y Q
      simp [one, ih, add_mul]

theorem eq_of_certificate (hx : x ≠ 0) (hy : y ≠ 0) (F H H' Q : Terms)
    (cert : normalize (H' ++ neg H ++ neg (multiply F Q)) = [])
    (hF : eval x y F = 0) : eval x y H' = eval x y H := by
  have he := congrArg (eval x y) cert
  simp only [eval_normalize, eval_append, eval_neg, eval_multiply x y hx hy, hF,
    zero_mul, neg_zero, add_zero, eval_nil] at he
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)

end Eval

def reflect (P : Terms) : Terms := P.map fun m => (-m.1, -m.2.1, m.2.2)

def shift (i j : ℤ) (P : Terms) : Terms := P.map fun m => (i+m.1, j+m.2.1, m.2.2)

inductive Chart where
  | xPositive | xNegative | yPositive | yNegative

def allowed (side : Chart) (m : Term) : Prop :=
  match side with
  | .xPositive => 0 ≤ m.1
  | .xNegative => m.1 ≤ 0
  | .yPositive => 0 ≤ m.2.1
  | .yNegative => m.2.1 ≤ 0

instance (side : Chart) (m : Term) : Decidable (allowed side m) := by
  cases side <;> unfold allowed <;> infer_instance

def mass (P : Terms) : ℕ := (P.map fun m => m.2.2.natAbs).sum


def determinant (d : Bool) (s t v : ℤ) : Terms :=
  if d then
    [(4,4,-s*v), (8,4,-v), (1,3,-s*t), (5,3,t), (7,3,t*v), (0,2,2*s),
     (8,2,-2*s), (1,1,-t*v), (3,1,-t), (7,1,s*t), (0,0,v), (4,0,s*v)]
  else
    [(4,4,-2*s), (7,4,t), (0,3,s*v), (3,3,-t*v), (8,3,-v), (1,2,s*t),
     (7,2,-s*t), (0,1,v), (5,1,t*v), (8,1,-s*v), (1,0,-t), (4,0,2*s)]

theorem eval_determinant {K : Type*} [Field K] (d s t v : Bool) (x y : K) :
    eval x y (determinant d (signed s 1) (signed t 1) (signed v 1)) =
      equation (if d then .D else .B) x y s t v := by
  rw [EFEPhaseBoundary.branch_model]
  cases d <;> cases s <;> cases t <;> cases v <;>
    norm_num [determinant, signed, eval, termEval, EFEBDBranch.clearedDet] <;> ring

#print axioms eq_of_certificate
#print axioms eval_determinant

end ThreePrimeResidual.EFERungeBD
