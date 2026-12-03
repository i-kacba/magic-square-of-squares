import MagicSquareResearch.ThreePrimePhysicalWords

/-! Incidence and projective separation for the physical Gaussian rows. -/
namespace ThreePrimeResidual.Physical

open MagicSquareCenter MagicSquares.Witness

def AtMostOne (P : Fin 4 → Prop) := ∀ i j, P i → P j → i=j

private theorem factorDvd {z : G} {s : ℕ} (h : normZ z=s) {n i : ℕ} (lo : 0 < i) (hi : i < n) :
    (s:G) ∣ block z n i := by
  have E : (s:G) = z*star z := by rw [←Int.cast_natCast,←h,normZ_eq,Zsqrtd.norm_eq_mul_conj]
  rw [E]
  exact mul_dvd_mul (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))

private theorem only_one {e s : ℕ} {x y : ℤ} (hs : s.Prime) (se : s∣e)
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {M : Rows} {a b c : G} (aligned : Matches M a b c x y) (P : Fin 4 → Prop)
    (divides : ∀ j, P j → (s:G) ∣ M.col a b c j) : AtMostOne P := by
  have mod4 := primitive_center_prime_mod_four hs se prim sq
  have divDir (j) (H : P j) : (s:ℤ) ∣ directions x y j := by
    have d := (dvd_pow_self (s:ℤ) (by decide : 2≠0)).trans
      (FullPrime.rational_square_divides_offset (divides j H))
    rcases abs_eq_abs.mp (aligned j) with K|K <;> rw [K]
    · exact d
    · exact dvd_neg.mpr d
  intro i j I J
  by_contra ne
  exact no_two_directions hs (by omega) ne (primitive_center_prime_not_dvd_both_offsets prim hs se)
    ⟨divDir i I,divDir j J⟩

theorem physical_row_shapes {e p q r : ℕ} (he : e=p^2*q*r) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) {x y : ℤ} (prim : Primitive (grid ((e:ℤ)^2) x y))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {M : Rows} {a b c : G} (ha : normZ a=p) (hb : normZ b=q) (hc : normZ c=r)
    (aligned : Matches M a b c x y) :
    AtMostOne (fun j => M.P j ≠ 0) ∧ AtMostOne (fun j => M.Q j=1) ∧ AtMostOne (fun j => M.R j=1) := by
  have pe : p ∣ e := by rw [he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) _) _
  have qe : q ∣ e := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
  have re : r ∣ e := by rw [he]; exact dvd_mul_left r _
  refine ⟨only_one hp pe prim sq aligned _ ?_,only_one hq qe prim sq aligned _ ?_,
    only_one hr re prim sq aligned _ ?_⟩
  · intro j h
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact factorDvd ha (by omega) (by have := (M.P j).isLt; omega)
  · intro j h
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact factorDvd hb (by rw [h]; decide) (by rw [h]; decide)
  · intro j h
    apply dvd_mul_of_dvd_right
    exact factorDvd hc (by rw [h]; decide) (by rw [h]; decide)

/-- Distinct cells prohibit coincident columns. In the intermediate case
all p-weights are negative, so equality up to sign is equality. -/
theorem projectively_separated {M : Rows} {a b c : G} {x y : ℤ}
    (aligned : Matches M a b c x y) (injective : Function.Injective fun j => |directions x y j|)
    {i j : Fin 4} (P : M.P i=M.P j) (Q : M.Q i=M.Q j) (R : M.R i=M.R j) : i=j := by
  apply injective
  change |directions x y i| = |directions x y j|
  rw [aligned i,aligned j]
  simp only [Rows.col,P,Q,R]

def code (row : Fin 4 → Fin 3) : Fin 81 :=
  ⟨27*(row 0).val+9*(row 1).val+3*(row 2).val+(row 3).val,by
    have := (row 0).isLt; have := (row 1).isLt; have := (row 2).isLt; have := (row 3).isLt
    omega⟩

/- The ternary encoding preserves the digits and the single-exception test. -/
set_option maxHeartbeats 0 in
private theorem coding : ∀ x : Fin 4 → Fin 3,
    (∀ i : Fin 4, Audit.digit (code x) i = (x i).val) ∧
    (Audit.rowShape (code x)=true ↔ AtMostOne (fun j => x j=1)) := by
  intro x
  let v : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 4 → Fin 3) := fun a b c d => ![a,b,c,d]
  have finite : ∀ a b c d : Fin 3,
      (∀ i : Fin 4, Audit.digit (code (v a b c d)) i = ((v a b c d) i).val) ∧
      (Audit.rowShape (code (v a b c d))=true ↔ ∀ i j, v a b c d i=1 → v a b c d j=1 → i=j) := by
    decide +kernel
  have e : x = v (x 0) (x 1) (x 2) (x 3) := by funext i; fin_cases i <;> rfl
  simpa only [←e,AtMostOne] using finite (x 0) (x 1) (x 2) (x 3)

theorem code_digit (x : Fin 4 → Fin 3) (i : Fin 4) : Audit.digit (code x) i=(x i).val :=
  (coding x).1 i

theorem row_shape {x : Fin 4 → Fin 3} (h : AtMostOne (fun j => x j=1)) :
    Audit.rowShape (code x)=true := (coding x).2.mpr h

#print axioms physical_row_shapes
#print axioms projectively_separated
end ThreePrimeResidual.Physical
