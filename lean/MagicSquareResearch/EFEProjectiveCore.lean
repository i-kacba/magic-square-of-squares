import MagicSquareResearch.ExtremePrimeFrame
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Projective reduction of the two EFE determinants with full middle prime. -/

namespace ThreePrimeResidual.EFEProjective

open FullPrime

abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R (-1 : R) 0

def reduce (l : ℕ) : G →+* Quad (ZMod l) where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

@[simp] theorem reduce_re (l : ℕ) (z : G) : (reduce l z).re = (z.re : ZMod l) := rfl
@[simp] theorem reduce_im (l : ℕ) (z : G) : (reduce l z).im = (z.im : ZMod l) := rfl

@[simp] theorem reduce_star (l : ℕ) (z : G) : reduce l (star z) = star (reduce l z) := by
  ext <;> simp

/-- Prime norm ensures primitive coordinates at every auxiliary prime, also
when the auxiliary prime is the norm itself. -/
theorem reduce_ne_zero_of_prime_norm {l r : ℕ} (hl : 1 < l) (hr : r.Prime)
    {c : G} (hc : normZ c = r) : reduce l c ≠ 0 := by
  intro h
  have hre : (c.re : ZMod l) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (c.im : ZMod l) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  have hdiv : (l : ℤ)^2 ∣ (r : ℤ) := by
    rw [← hc, normZ]
    exact dvd_add (pow_dvd_pow_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre) 2)
      (pow_dvd_pow_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him) 2)
  have hd : l^2 ∣ r := by exact_mod_cast hdiv
  have el : l = r := ((Nat.dvd_prime hr).mp
    ((dvd_pow_self l (by decide : (2 : ℕ) ≠ 0)).trans hd)).resolve_left (by omega)
  subst r
  have h := Nat.le_of_dvd hr.pos hd
  nlinarith

section Ring

variable {R : Type*} [CommRing R]

abbrev scalar (x : R) : Quad R := algebraMap R (Quad R) x

@[simp] theorem scalar_star (x : R) : star (scalar x) = scalar x := by ext <;> simp

@[simp] theorem scalar_re (x : R) (z : Quad R) : (scalar x*z).re = x*z.re := by simp
@[simp] theorem scalar_im (x : R) (z : Quad R) : (scalar x*z).im = x*z.im := by simp

/-- `d = false` selects pattern B and `d = true` selects pattern D. -/
def columns (d : Bool) (a c : Quad R) : Fin 4 → Quad R :=
  let A := (star a)^8
  let M := a^2*(star a)^6
  let U := (star c)^4
  let V := c^4
  let W := (c * star c)^2
  if d then ![A*U, star A*U, M*W, star A*V]
  else ![A*U, A*V, star M*V, star A*W]

def determinant (z : Fin 4 → Quad R) (s t v : Bool) : R :=
  let S := z 0 + signed s (z 1) - signed t (z 2)
  let T := z 0 - signed s (z 1) - signed v (z 3)
  S.re * T.im - S.im * T.re

theorem columns_scale (d : Bool) (x y : R) (a c : Quad R) (j : Fin 4) :
    columns d (scalar x*a) (scalar y*c) j = scalar (x^8*y^4) * columns d a c j := by
  cases d <;> fin_cases j <;>
    simp [columns, star_mul, star_pow, mul_pow, map_mul, map_pow] <;> ring

private theorem determinant_scale (z : Fin 4 → Quad R) (x : R) (s t v : Bool) :
    determinant (fun j => scalar x * z j) s t v = x^2 * determinant z s t v := by
  cases s <;> cases t <;> cases v <;> simp [determinant, signed] <;> ring

theorem eval_scale (d : Bool) (x y : R) (a c : Quad R) (s t v : Bool) :
    determinant (columns d (scalar x*a) (scalar y*c)) s t v =
      (x^8*y^4)^2 * determinant (columns d a c) s t v := by
  rw [show columns d (scalar x*a) (scalar y*c) =
      fun j => scalar (x^8*y^4) * columns d a c j from funext (columns_scale d x y a c)]
  exact determinant_scale _ _ _ _ _

theorem columns_star (d : Bool) (a c : Quad R) (j : Fin 4) :
    columns d (star a) (star c) j = star (columns d a c j) := by
  cases d <;> fin_cases j <;> simp [columns, star_mul, star_pow, mul_comm]

theorem determinant_star (z : Fin 4 → Quad R) (s t v : Bool) :
    determinant (fun j => star (z j)) s t v = -determinant z s t v := by
  cases s <;> cases t <;> cases v <;> simp [determinant, signed] <;> ring

def rotate (a : Quad R) : Quad R := ⟨-a.im, a.re⟩

theorem columns_rotate (d : Bool) (a c : Quad R) (j : Fin 4) :
    columns d (rotate a) c j = columns d a c j := by
  let I : Quad R := ⟨0, 1⟩
  have rot : rotate a = I*a := by ext <;> simp [rotate, I]
  have h2 : I^2 = -1 := by ext <;> simp [I, pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h4 : I^4 = 1 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h2]; simp
  have h6 : I^6 = -1 := by rw [show (6:ℕ) = 4+2 by decide, pow_add, h4, h2, one_mul]
  have h8 : I^8 = 1 := by rw [show (8:ℕ) = 4*2 by decide, pow_mul, h4, one_pow]
  have Hstar : star I = -I := by ext <;> simp [I]
  have c6 : (star I)^6 = -1 := by rw [Hstar, (by decide : Even (6:ℕ)).neg_pow, h6]
  have c8 : (star I)^8 = 1 := by rw [Hstar, (by decide : Even (8:ℕ)).neg_pow, h8]
  have a8 : (star (I*a))^8 = (star a)^8 := by rw [star_mul, mul_pow, c8, mul_one]
  have mix : (I*a)^2 * (star (I*a))^6 = a^2*(star a)^6 := by
    simp [mul_pow, star_mul, h2, c6]
  rw [rot]
  simp only [columns, a8, mix]

theorem columns_neg (d : Bool) (a c : Quad R) (j : Fin 4) :
    columns d (-a) c j = columns d a c j := by
  have h : rotate (rotate a) = -a := by ext <;> rfl
  rw [← h, columns_rotate, columns_rotate]

/-- The projective point at infinity is `none`. Affine points have second
coordinate 1. -/
def representative : Option R → Quad R
  | none => ⟨1, 0⟩
  | some t => ⟨t, 1⟩

def NoRoot (d : Bool) (a : Quad R) (s t v : Bool) : Prop :=
  ∀ C : Option R, determinant (columns d a (representative C)) s t v ≠ 0

end Ring

section Field

variable {K : Type*} [Field K]

theorem normalize_projective {z : Quad K} (hz : z ≠ 0) :
    ∃ (x : K) (A : Option K), x ≠ 0 ∧ z = scalar x * representative A := by
  by_cases h : z.im = 0
  · have h' : z.re ≠ 0 := fun h' => hz (by ext <;> simp [h, h'])
    refine ⟨z.re, none, h', ?_⟩
    ext <;> simp [representative, h]
  · refine ⟨z.im, some (z.re/z.im), h, ?_⟩
    ext
    · simp only [representative, scalar_re]
      rw [mul_comm, div_mul_cancel₀ _ h]
    · simp [representative]

theorem noRoot_of_primitive {d : Bool} {a c : Quad K} {s t v : Bool}
    (hc : c ≠ 0) (h : NoRoot d a s t v) :
    determinant (columns d a c) s t v ≠ 0 := by
  obtain ⟨x, C, hx, hc'⟩ := normalize_projective hc
  have e := eval_scale d (1 : K) x a (representative C) s t v
  simp only [map_one, one_mul, one_pow, ← hc'] at e
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (h C)

end Field

end ThreePrimeResidual.EFEProjective
