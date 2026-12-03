import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! Reflection from ascending coefficient lists to polynomials, and a
degree-preserving modular Bézout test over the rationals. -/

namespace EFEBDBranch.Coeffs
open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def poly : List R → R[X]
  | [] => 0
  | a :: xs => C a + X * poly xs

def add : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: add xs ys

def sub (xs ys : List R) : List R :=
  add xs (ys.map (-·))

def mul : List R → List R → List R
  | [], _ => []
  | a :: xs, ys => add (ys.map (a * ·)) (0 :: mul xs ys)

def pow (xs : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => mul xs (pow xs n)

@[simp] theorem poly_add (xs ys : List R) : poly (add xs ys) = poly xs + poly ys := by
  induction xs generalizing ys with
  | nil => simp [add, poly]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add, poly]
    | cons b ys => simp [add, poly, ih]; ring

private theorem poly_neg (ys : List R) : poly (ys.map (-·)) = -poly ys := by
  induction ys with
  | nil => simp [poly]
  | cons y ys ih => simp [poly, ih, add_comm]

@[simp] theorem poly_sub (xs ys : List R) : poly (sub xs ys) = poly xs - poly ys := by
  simp [sub, poly_neg, sub_eq_add_neg]

private theorem poly_scale (a : R) (ys : List R) : poly (ys.map (a*·)) = C a * poly ys := by
  induction ys with
  | nil => simp [poly]
  | cons y ys ih => simp [poly, ih, C_mul]; ring

@[simp] theorem poly_mul (xs ys : List R) : poly (mul xs ys) = poly xs * poly ys := by
  induction xs with
  | nil => simp [mul, poly]
  | cons x xs ih => simp [mul, poly, poly_scale, ih]; ring

@[simp] theorem poly_pow (xs : List R) (n : ℕ) : poly (pow xs n) = poly xs ^ n := by
  induction n with
  | zero => simp [pow, poly]
  | succ n ih => simp [pow, ih, pow_succ']

@[simp] theorem poly_single (a : R) : poly [a] = C a := by simp [poly]

theorem poly_map {S : Type*} [CommRing S] (f : R →+* S) (xs : List R) :
    poly (xs.map f) = (poly xs).map f := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih => simp [poly, ih]

def weight (n : ℕ) : List R → List R
  | [] => []
  | a :: xs => ((n : R)*a) :: weight (n+1) xs

def diff (xs : List R) : List R := weight 1 xs.tail

private theorem poly_weight (n : ℕ) (xs : List R) :
    poly (weight n xs) = C (n : R) * poly xs + X * derivative (poly xs) := by
  induction xs generalizing n with
  | nil => simp [weight, poly]
  | cons a xs ih =>
    simp [weight, poly, ih, C_mul, derivative_add, derivative_mul, Nat.cast_add, C_add]
    ring

@[simp] theorem poly_diff (xs : List R) : poly (diff xs) = derivative (poly xs) := by
  cases xs with
  | nil => simp [diff, poly, weight]
  | cons a xs => simp [diff, poly, poly_weight, derivative_add, derivative_mul]

@[simp] theorem poly_replicate_zero (n : ℕ) : poly (List.replicate n (0 : R)) = 0 := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp [List.replicate_succ, poly, ih]

@[simp] theorem poly_append_zeros (xs : List R) (n : ℕ) :
    poly (xs ++ List.replicate n 0) = poly xs := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih => simp [poly, ih]

@[simp] theorem coeff_poly (xs : List R) (n : ℕ) : (poly xs).coeff n = xs[n]?.getD 0 := by
  induction xs generalizing n with
  | nil => cases n <;> simp [poly]
  | cons a xs ih =>
    cases n with
    | zero => simp [poly]
    | succ n => simp [poly, coeff_X_mul, ih]

theorem degree_eq {xs : List R} {n : ℕ} (h : xs.length = n + 1)
    (hn : xs[n]?.getD 0 ≠ 0) : (poly xs).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_poly, List.getElem?_eq_none (by omega)]
    rfl
  · simpa only [coeff_poly] using hn

def bezoutProduct (xs u v : List R) : List R := add (mul u xs) (mul v (diff xs))

theorem bezout_sound {xs u v : List R} {n : ℕ}
    (h : bezoutProduct xs u v = 1 :: List.replicate n 0) :
    IsCoprime (poly xs) (derivative (poly xs)) := by
  refine ⟨poly u, poly v, ?_⟩
  have he := congrArg poly h
  simpa [bezoutProduct, poly] using he

end EFEBDBranch.Coeffs

namespace EFEBDBranch
open Polynomial

theorem rat_separable_of_modular {l : ℕ} [Fact l.Prime] {f : ℤ[X]} (hf : f ≠ 0)
    (hm : (f.map (Int.castRingHom (ZMod l))).natDegree = f.natDegree)
    (hn : (f.derivative.map (Int.castRingHom (ZMod l))).natDegree = f.derivative.natDegree)
    (h : IsCoprime (f.map (Int.castRingHom (ZMod l)))
      (f.derivative.map (Int.castRingHom (ZMod l)))) :
    (f.map (Int.castRingHom ℚ)).Separable := by
  let rho := Int.castRingHom (ZMod l)
  let psi := Int.castRingHom ℚ
  have hM : resultant (f.map rho) (f.derivative.map rho) f.natDegree f.derivative.natDegree ≠ 0 := by
    rw [← hm, ← hn]
    exact resultant_ne_zero _ _ h
  have hZ : resultant f f.derivative ≠ 0 := by
    intro hz
    exact hM (by rw [resultant_map_map, hz, map_zero])
  have hi : Function.Injective psi := Int.cast_injective
  have hfQ : f.map psi ≠ 0 := by
    intro hz
    apply hf
    apply Polynomial.map_injective psi hi
    simpa using hz
  change IsCoprime (f.map psi) (derivative (f.map psi))
  rw [derivative_map]
  by_contra hb
  have H := (resultant_eq_zero_iff (f := f.map psi) (g := f.derivative.map psi)).mpr
    ⟨Or.inl hfQ, hb⟩
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map] at H
  exact hZ (hi (by simpa using H))

end EFEBDBranch
