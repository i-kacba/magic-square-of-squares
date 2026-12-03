import MagicSquareResearch.EFEDyadicFactor
import MagicSquareResearch.EFEProjectiveCore

/-! Integer determinant and homogeneous binary forms for the A/C frames. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime EFEFullPrime
open EFEDyadicFactor (pat)

/-- The stripped columns of the original full-prime test. -/
def columns (first : Bool) (a c : G) : Fin 4 → G :=
  let A := a^8
  let U := (star a)^8
  let C := c^4
  let V := (star c)^4
  let W := c^2 * (star c)^2
  if first then ![U*V, U*C, a^6*(star a)^2*W, A*C]
  else ![U*V, A*C, a^2*(star a)^6*W, A*V]

theorem columns_eq (first : Bool) (a c : G) (j : Fin 4) :
    strippedColumn (pat first) a c j = columns first a c j := by
  cases first <;> fin_cases j <;>
    norm_num [pat, strippedColumn, baseColumn, pWeight, qPositive, rWeight, strip,
      factor, columns, star_mul, star_pow, mul_pow, pow_mul, Int.toNat]
  all_goals ring_nf <;> simp only [true_or]

def det (first s t v : Bool) (a c : G) : ℤ :=
  let z := columns first a c
  proj (errorPlus z s t) (errorMinus z s v)

theorem det_stripped (first s t v : Bool) (a c : G) :
    det first s t v a c =
      proj (errorPlus (strippedColumn (pat first) a c) s t)
        (errorMinus (strippedColumn (pat first) a c) s v) := by
  unfold det
  rw [show strippedColumn (pat first) a c = columns first a c from funext (columns_eq _ _ _)]

theorem fourth_coords (x y : ℤ) :
    (⟨x, y⟩ : G)^4 = ⟨x^4 - 6*x^2*y^2 + y^4, 4*x^3*y - 4*x*y^3⟩ := by
  ext <;> simp only [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_two,
    Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem mixed_coords (x y : ℤ) :
    (⟨x, y⟩ : G)^2 * star ((⟨x, y⟩ : G)^2) = ⟨(x^2 + y^2)^2, 0⟩ := by
  ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem det_coords (first s t v : Bool) (a : G) (x y : ℤ) :
    let C : G := ⟨x^4 - 6*x^2*y^2 + y^4, 4*x^3*y - 4*x*y^3⟩
    let W : G := ⟨(x^2 + y^2)^2, 0⟩
    let z : Fin 4 → G :=
      if first then ![(star a)^8*star C, (star a)^8*C, a^6*(star a)^2*W, a^8*C]
      else ![(star a)^8*star C, a^8*C, a^2*(star a)^6*W, a^8*star C]
    det first s t v a ⟨x,y⟩ = proj (errorPlus z s t) (errorMinus z s v) := by
  simp only [det, columns, ← star_pow, fourth_coords, mixed_coords]

/-- Homogeneous evaluation, starting at the coefficient of the highest power of x. -/
def eval {R : Type*} [CommRing R] : List ℤ → R → R → R
  | [], _, _ => 0
  | k :: ks, x, y => (k : R) * x^ks.length + y * eval ks x y

theorem eval_scale {R : Type*} [CommRing R] (ks : List ℤ) (d x y : R) :
    eval ks (d*x) (d*y) = d^(ks.length - 1) * eval ks x y := by
  induction ks with
  | nil => simp [eval]
  | cons k ks ih =>
    cases ks with
    | nil => simp [eval]
    | cons h hs =>
      simp only [List.length_cons, Nat.add_sub_cancel, eval] at ih ⊢
      rw [ih, mul_pow, pow_succ d]
      ring

theorem eval_cast {R : Type*} [CommRing R] (ks : List ℤ) (x y : ℤ) :
    (↑(eval (R := ℤ) ks x y) : R) = eval ks (x : R) (y : R) := by
  induction ks <;> simp [eval, *]

/-- Check the affine line and the point at infinity. -/
def NoRoot (l : ℕ) (ks : List ℤ) : Prop :=
  ∀ C : Option (ZMod l), eval ks (EFEProjective.representative C).re
    (EFEProjective.representative C).im ≠ 0

/-- Enumerate the affine line by canonical residues and check infinity separately. -/
theorem noRoot_of_fin {l : ℕ} {ks : List ℤ} (hl : l ≠ 0)
    (hInf : eval ks (1 : ZMod l) 0 ≠ 0)
    (hAff : ∀ t : Fin l, eval ks (t.val : ZMod l) 1 ≠ 0) : NoRoot l ks := by
  let _ : NeZero l := ⟨hl⟩
  intro C
  cases C with
  | none => exact hInf
  | some t =>
    change eval ks t (1 : ZMod l) ≠ 0
    simpa only [ZMod.natCast_zmod_val] using hAff ⟨t.val, t.val_lt⟩

theorem eval_ne {r l : ℕ} (hr : r.Prime) (hl : l.Prime) {c : G}
    (nc : normZ c = r) {ks : List ℤ} (hroot : NoRoot l ks) :
    eval ks c.re c.im ≠ 0 := by
  let _ : Fact l.Prime := ⟨hl⟩
  let z := EFEProjective.reduce l c
  obtain ⟨d, C, hd, he⟩ := EFEProjective.normalize_projective
    (EFEProjective.reduce_ne_zero_of_prime_norm hl.one_lt hr nc)
  intro h
  have hh : eval ks z.re z.im = 0 := by
    simpa [z, eval_cast] using congrArg (Int.castRingHom (ZMod l)) h
  change z = _ at he
  rw [he, EFEProjective.scalar_re, EFEProjective.scalar_im, eval_scale] at hh
  exact mul_ne_zero (pow_ne_zero _ hd) (hroot C) hh

def rotate (a : G) : G := ⟨-a.im, a.re⟩

theorem rotate_twice (a : G) : rotate (rotate a) = -a := by ext <;> simp [rotate]

theorem det_rotate (first s t v : Bool) (a c : G) :
    det first s t v (rotate a) c = det first s t v a c := by
  let J : G := ⟨0, 1⟩
  have h : rotate a = J*a := by ext <;> simp [rotate, J, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hJ : star J = -J := by ext <;> simp [J]
  have h2 : J^2 = -1 := by decide
  have h6 : J^6 = -1 := by rw [show (6:ℕ) = 2*3 by decide, pow_mul, h2]; decide
  have h8 : J^8 = 1 := by rw [show (8:ℕ) = 2*4 by decide, pow_mul, h2]; decide
  have hstar2 : (star J)^2 = -1 := by rw [hJ, (by decide : Even (2:ℕ)).neg_pow, h2]
  have hstar6 : (star J)^6 = -1 := by rw [hJ, (by decide : Even (6:ℕ)).neg_pow, h6]
  have hstar8 : (star J)^8 = 1 := by rw [hJ, (by decide : Even (8:ℕ)).neg_pow, h8]
  cases first <;> simp [det, columns, h, star_mul, mul_pow, h2, h6, h8, hstar2, hstar6, hstar8]

private theorem columns_star (first : Bool) (a c : G) (j : Fin 4) :
    columns first (star a) (star c) j = star (columns first a c j) := by
  cases first <;> fin_cases j <;>
    simp [columns, star_pow, star_mul, Matrix.cons_val_two, Matrix.cons_val_three, mul_comm]

theorem det_star (first s t v : Bool) (a c : G) :
    det first s t v (star a) (star c) = -det first s t v a c := by
  change proj (errorPlus _ _ _) (errorMinus _ _ _) = _
  rw [show columns first (star a) (star c) = fun j => star (columns first a c j) from
    funext (columns_star _ _ _)]
  cases s <;> cases t <;> cases v <;>
    simp [det, errorPlus, errorMinus, signed, proj, Zsqrtd.im_mul] <;> ring

/-- Only the determinant's nonzero axial factors can be canceled. -/
def axisValue (axis : Option Bool) (a c : G) : ℤ :=
  match axis with
  | none => 1
  | some false => ((a*c)^2).re
  | some true => ((a*c)^2).im

structure Data where
  l : ℕ
  content : ℤ
  axis : Option Bool
  coeffs : List ℤ

def Data.Valid (d : Data) (first s t v : Bool) (a : G) : Prop :=
  d.l.Prime ∧ 0 < d.content ∧
  d.coeffs.foldl (fun g k => Nat.gcd g k.natAbs) 0 = 1 ∧
  (∀ x y : ℤ, det first s t v a ⟨x,y⟩ =
    d.content * axisValue d.axis a ⟨x,y⟩ * eval d.coeffs x y) ∧
  NoRoot d.l d.coeffs

theorem Data.Valid.det_ne {d : Data} {first s t v : Bool} {a c : G} {r : ℕ}
    (h : d.Valid first s t v a) (hr : r.Prime) (nc : normZ c = r)
    (ha : ((a*c)^2).re ≠ 0 ∧ ((a*c)^2).im ≠ 0) : det first s t v a c ≠ 0 := by
  obtain ⟨hl, hcontent, _, hid, hroot⟩ := h
  have haxis : axisValue d.axis a c ≠ 0 := by
    cases d.axis with
    | none => simp [axisValue]
    | some b => cases b <;> simp [axisValue, ha.1, ha.2]
  obtain ⟨x, y⟩ := c
  rw [hid]
  exact mul_ne_zero (mul_ne_zero hcontent.ne' haxis) (eval_ne hr hl nc hroot)

end ThreePrimeResidual.EFESaturatedCertificate
