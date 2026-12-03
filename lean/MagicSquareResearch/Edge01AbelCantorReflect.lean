import MagicSquareResearch.MixedCantorLogArithmetic

/-! Reflection of finite polynomial identities by explicit coefficient lists. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor.Reflect

open Polynomial
open MagicSquareCenter.MixedCantorLog (poly)
noncomputable section

def addList {S : Type*} [Add S] : List S → List S → List S
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::addList as bs

def mulList {S : Type*} [Semiring S] : List S → List S → List S
  | [], _ => []
  | a::as, b => addList (b.map (a*·)) (0::mulList as b)

theorem poly_add {S : Type*} [Ring S] (a b : List S) :
    poly (addList a b)=poly a+poly b := by
  induction a generalizing b with
  | nil => simp [addList,poly]
  | cons a as ih =>
    cases b with
    | nil => simp [addList,poly]
    | cons b bs =>
      simp only [addList,poly,map_add,ih,mul_add]
      abel

private theorem poly_scale {S : Type*} [CommRing S] (a : S) (p : List S) :
    poly (p.map (a*·))=C a*poly p := by
  induction p with
  | nil => simp [poly]
  | cons b bs ih =>
    simp only [List.map_cons,poly,map_mul,ih]
    ring

theorem poly_mul {S : Type*} [CommRing S] (a b : List S) :
    poly (mulList a b)=poly a*poly b := by
  induction a with
  | nil => simp [mulList,poly]
  | cons a as ih =>
    simp only [mulList,poly_add,poly_scale,poly,ih,map_zero,zero_add]
    ring

theorem poly_neg {S : Type*} [Ring S] (a : List S) :
    poly (a.map (-·))= -poly a := by
  induction a with
  | nil => simp [poly]
  | cons a as ih => simp [poly,ih,add_comm]

theorem coeff_poly {S : Type*} [Ring S] (a : List S) (n : ℕ) :
    (poly a).coeff n=a[n]?.getD 0 := by
  induction a generalizing n with
  | nil => simp [poly]
  | cons a as ih =>
    cases n with
    | zero => simp [poly,coeff_X_mul]
    | succ n => simp [poly,coeff_X_mul,ih]

theorem degree_lt_length {S : Type*} [Ring S] (a : List S) :
    (poly a).degree < (a.length : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [coeff_poly,List.getElem?_eq_none (by omega : a.length≤n)]
  rfl

def check {S : Type*} [Zero S] [DecidableEq S] (a b : List S) : Bool :=
  (List.range (max a.length b.length)).all
    (fun n => decide (a[n]?.getD 0=b[n]?.getD 0))

/-- The arithmetic is evaluated on lists. Equality of polynomials follows
from the coefficient theorem, including any padded trailing zeros. -/
theorem eq_of_check {S : Type*} [Ring S] [DecidableEq S] {a b : List S}
    (h : check a b=true) : poly a=poly b := by
  apply Polynomial.ext
  intro n
  rw [coeff_poly,coeff_poly]
  by_cases hn : n < max a.length b.length
  · have v := List.all_eq_true.mp h n (List.mem_range.mpr hn)
    exact of_decide_eq_true v
  · have ha : a.length≤n := (le_max_left ..).trans (le_of_not_gt hn)
    have hb : b.length≤n := (le_max_right ..).trans (le_of_not_gt hn)
    rw [List.getElem?_eq_none ha,List.getElem?_eq_none hb]

#print axioms eq_of_check

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor.Reflect

