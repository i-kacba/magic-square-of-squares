import MagicSquareResearch.EFERungeDyadic
import MagicSquareResearch.EFERungeBDLaurent

namespace ThreePrimeResidual.EFERunge
open EFERungeBD EFEPhaseFibers

def coefficientSum (P : Terms) : ℤ := (P.map fun m => m.2.2).sum

private theorem multiples (P : Terms) {d : G} {x y : K} (x0 : x≠0) (y0 : y≠0)
    (X : NearOne d x) (X' : NearOne d x⁻¹) (Y : NearOne d y) (Y' : NearOne d y⁻¹) :
    Multiple d 64 (eval x y P + eval x y (reflect P) - 2*(coefficientSum P:K)) ∧
    Multiple d 16 (eval x y P - eval x y (reflect P)) := by
  induction P with
  | nil =>
    constructor <;> refine ⟨0,by simpa using Away.integer d 0,?_⟩ <;>
      simp [reflect,coefficientSum]
  | cons m ms ih =>
    let u := x^m.1*y^m.2.1
    let v := x^(-m.1)*y^(-m.2.1)
    have U : NearOne d u := (near_zpow X X' _).mul (near_zpow Y Y' _)
    have V : NearOne d v := (near_zpow X X' _).mul (near_zpow Y Y' _)
    have inv : u*v=1 := by
      dsimp [u,v]
      rw [mul_mul_mul_comm,←zpow_add₀ x0,←zpow_add₀ y0]
      simp
    obtain ⟨even,odd⟩ := reciprocal_pair U V inv
    let k := m.2.2
    have H := (even.smulInt k).add ih.1
    have I := (odd.smulInt k).add ih.2
    have coeff : coefficientSum (m::ms)=k+coefficientSum ms := rfl
    have rev : reflect (m::ms)=(-m.1,-m.2.1,m.2.2)::reflect ms := rfl
    rw [rev,coeff,Int.cast_add,eval_cons,eval_cons]
    constructor
    · convert H using 1
      dsimp [termEval,u,v,k]
      ring
    · convert I using 1
      dsimp [termEval,u,v,k]
      ring

/-- A symmetric value is congruent to its value at (1,1) modulo 64.
The difference of a polynomial and its reciprocal has zero residue modulo 16. -/
theorem congruences_of_odd_norms (P : Terms) {p r : ℕ} {a c : G} (an : a≠0) (cn : c≠0)
    (po : p%2=1) (ro : r%2=1) (na : normZ a=p) (nc : normZ c=r) :
    (∀ z : G, eval (phase a) (phase c) (P ++ reflect P) = emb z →
        (64:G) ∣ z - ((2*coefficientSum P:ℤ):G)) ∧
    (∀ z : G, eval (phase a) (phase c) (P ++ neg (reflect P)) = emb z → (16:G) ∣ z) := by
  obtain ⟨X,I,Y,J⟩ := near_of_odd_norms an cn po ro na nc
  have nz {w : G} (hw : w≠0) : phase w≠0 :=
    div_ne_zero (emb_ne (pow_ne_zero _ hw)) (emb_ne (pow_ne_zero _ (by simpa using hw)))
  obtain ⟨H,T⟩ := multiples P (nz an) (nz cn) X I Y J
  constructor
  · intro z hz
    rw [eval_append] at hz
    rw [hz] at H
    have co : IsCoprime (64:G) (commonOddDen p r) := by
      convert coprime_dyadic p r 6 po ro using 1 <;> norm_num
    apply Multiple.extract co
    simpa [map_ofNat] using H
  · intro z hz
    rw [eval_append,eval_neg,←sub_eq_add_neg] at hz
    rw [hz] at T
    have co : IsCoprime (16:G) (commonOddDen p r) := by
      convert coprime_dyadic p r 4 po ro using 1 <;> norm_num
    exact T.extract co

theorem physical_congruences (P : Terms) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (po : p%2=1) (ro : r%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r) :
    (∀ z : G, eval (phase a) (phase c) (P ++ reflect P) = emb z →
        (64:G) ∣ z - ((2*coefficientSum P:ℤ):G)) ∧
    (∀ z : G, eval (phase a) (phase c) (P ++ neg (reflect P)) = emb z → (16:G) ∣ z) :=
  congruences_of_odd_norms P (generator_ne hp na) (generator_ne hr nc) po ro na nc

#print axioms congruences_of_odd_norms
#print axioms physical_congruences
end ThreePrimeResidual.EFERunge
