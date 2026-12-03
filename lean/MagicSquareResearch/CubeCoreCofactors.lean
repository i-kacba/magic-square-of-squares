import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! The two primitive content axes determine a common integer factor
for the signed cofactors of the square core. -/

namespace CubeCoreMinors

-- Cyclic order on the surviving rows and columns includes the cofactor sign.
private def cofactor (M : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  M (i + 1) (j + 1) * M (i + 2) (j + 2) -
  M (i + 1) (j + 2) * M (i + 2) (j + 1)

private def weight (d : Fin 3 → ℕ) (i : Fin 3) : ℤ :=
  if i = 1 then -(2 * (d i : ℤ)^2) else (d i : ℤ)^2

private theorem weighted_gcd_one {d : Fin 3 → ℕ}
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1) (odd : Odd (d 0)) :
    Int.gcd ((d 0:ℤ)^2) (Int.gcd (-(2*(d 1:ℤ)^2)) ((d 2:ℤ)^2))=1 := by
  simp only [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_mul]
  change ((d 0)^2).Coprime (Nat.gcd (2*(d 1)^2) ((d 2)^2))
  apply Nat.coprime_of_dvd'
  intro p pp h0 h12
  have p0 := pp.dvd_of_dvd_pow h0
  have ne2 : ¬p∣2 := fun h =>
    pp.not_dvd_one (odd.coprime_two_right.gcd_eq_one ▸ Nat.dvd_gcd p0 h)
  have both := Nat.dvd_gcd_iff.mp h12
  have p1 := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp both.1).resolve_left ne2)
  have p2 := pp.dvd_of_dvd_pow both.2
  exact dg ▸ Nat.dvd_gcd p0 (Nat.dvd_gcd p1 p2)

private theorem bezout_three {a b c : ℤ} (h : Int.gcd a (Int.gcd b c)=1) :
    ∃ r s t : ℤ, a*r+b*s+c*t=1 := by
  have H := Int.gcd_eq_gcd_ab a (Int.gcd b c : ℤ)
  rw [h] at H
  change (1:ℤ)=a*Int.gcdA a (Int.gcd b c)+(Int.gcd b c:ℤ)*Int.gcdB a (Int.gcd b c) at H
  let u := Int.gcdA a (Int.gcd b c)
  let v := Int.gcdB a (Int.gcd b c)
  change (1:ℤ)=a*u+(Int.gcd b c:ℤ)*v at H
  refine ⟨u,Int.gcdA b c*v,Int.gcdB b c*v,?_⟩
  calc
    _ = a*u+(b*Int.gcdA b c+c*Int.gcdB b c)*v := by ring
    _ = a*u+(Int.gcd b c:ℤ)*v := by rw [← Int.gcd_eq_gcd_ab b c]
    _ = 1 := H.symm

private theorem primitive_multiple {a b c x y z : ℤ} (c0 : c≠0)
    (prim : Int.gcd a (Int.gcd b c)=1) (px : a*z=c*x) (py : b*z=c*y) :
    ∃ t : ℤ, x=a*t ∧ y=b*t ∧ z=c*t := by
  obtain ⟨u,v,w,B⟩ := bezout_three prim
  let t := u*x+v*y+w*z
  have Z : z=c*t := by dsimp [t]; linear_combination -z*B+u*px+v*py
  rw [Z] at px py
  have X : x=a*t := by
    apply mul_left_cancel₀ c0
    linear_combination -px
  have Y : y=b*t := by
    apply mul_left_cancel₀ c0
    linear_combination -py
  exact ⟨t,X,Y,Z⟩

private def coreMatrix (c : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) : ℤ := (c i j:ℤ)^2

private theorem kernel_of_row_means {h c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (ep : ∀ j, 0<e j)
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2) :
    ∀ j, (d 0:ℤ)^2*coreMatrix c 0 j+ (-(2*(d 1:ℤ)^2))*coreMatrix c 1 j+
      (d 2:ℤ)^2*coreMatrix c 2 j=0 := by
  intro j
  have H : (h 0 j:ℤ)^2+(h 2 j:ℤ)^2=2*(h 1 j:ℤ)^2 := by exact_mod_cast rows j
  simp only [fac,Nat.cast_mul,mul_pow] at H
  apply mul_left_cancel₀ (show (e j:ℤ)^2≠0 by have := ep j; positivity)
  unfold coreMatrix
  linear_combination H

private theorem core_minor_nonzero {h c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2) :
    cofactor (coreMatrix c) 2 2 ≠ 0 := by
  intro z
  apply minor
  have Z := sub_eq_zero.mp z
  change (c 0 0 : ℤ)^2 * (c 1 1 : ℤ)^2 = (c 0 1 : ℤ)^2 * (c 1 0 : ℤ)^2 at Z
  have H : (h 0 0:ℤ)^2*(h 1 1:ℤ)^2 = (h 0 1:ℤ)^2*(h 1 0:ℤ)^2 := by
    simp only [fac,Nat.cast_mul,mul_pow]
    linear_combination (d 0:ℤ)^2*(d 1:ℤ)^2*(e 0:ℤ)^2*(e 1:ℤ)^2*Z
  exact_mod_cast H

private theorem abs_minor_bound {a b c d C : ℕ}
    (ha : a≤C) (hb : b≤C) (hc : c≤C) (hd : d≤C) :
    |(a:ℤ)^2*(b:ℤ)^2-(c:ℤ)^2*(d:ℤ)^2| ≤ (C:ℤ)^4 := by
  have cap (u v : ℕ) (hu : u≤C) (hv : v≤C) :
      0≤(u:ℤ)^2*(v:ℤ)^2 ∧ (u:ℤ)^2*(v:ℤ)^2≤(C:ℤ)^4 := by
    constructor
    · positivity
    · have N := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left hv 2)
      have I : (u:ℤ)^2*(v:ℤ)^2≤(C:ℤ)^2*(C:ℤ)^2 := by exact_mod_cast N
      calc
        _ ≤ _ := I
        _ = _ := by ring
  obtain ⟨a0,ab⟩ := cap a b ha hb
  obtain ⟨c0,cd⟩ := cap c d hc hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem cofactor_proportions (M : Fin 3 → Fin 3 → ℤ)
    (u : Fin 3 → ℤ) (kernel : ∀ j, u 0 * M 0 j + u 1 * M 1 j + u 2 * M 2 j = 0)
    (j : Fin 3) :
    u 0 * cofactor M 2 j = u 2 * cofactor M 0 j ∧
    u 1 * cofactor M 2 j = u 2 * cofactor M 1 j := by
  let a := j + 1
  let b := j + 2
  change
    u 0 * (M 0 a * M 1 b - M 0 b * M 1 a) =
      u 2 * (M 1 a * M 2 b - M 1 b * M 2 a) ∧
    u 1 * (M 0 a * M 1 b - M 0 b * M 1 a) =
      u 2 * (M 2 a * M 0 b - M 2 b * M 0 a)
  constructor
  · linear_combination M 1 b * kernel a - M 1 a * kernel b
  · linear_combination M 0 a * kernel b - M 0 b * kernel a

private theorem cofactor_transpose (M : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) :
    cofactor (fun k l => M l k) j i = cofactor M i j := by
  simp only [cofactor, mul_comm (M (i + 2) (j + 1)) (M (i + 1) (j + 2))]

private theorem cofactor_factorization (M : Fin 3 → Fin 3 → ℤ) (u v : Fin 3 → ℤ)
    (u2 : u 2 ≠ 0) (v2 : v 2 ≠ 0)
    (pu : Int.gcd (u 0) (Int.gcd (u 1) (u 2)) = 1)
    (pv : Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1)
    (left : ∀ j, u 0 * M 0 j + u 1 * M 1 j + u 2 * M 2 j = 0)
    (right : ∀ i, v 0 * M i 0 + v 1 * M i 1 + v 2 * M i 2 = 0)
    (nw : cofactor M 2 2 ≠ 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ i j, cofactor M i j = u i * v j * k := by
  have column (j : Fin 3) : ∃ t : ℤ, ∀ i, cofactor M i j = u i * t := by
    obtain ⟨p, q⟩ := cofactor_proportions M u left j
    obtain ⟨t, h0, h1, h2⟩ := primitive_multiple u2 pu p q
    refine ⟨t, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  choose t ht using column
  obtain ⟨p, q⟩ := cofactor_proportions (fun i j => M j i) v right 2
  simp only [cofactor_transpose, ht] at p q
  have t0 : v 0 * t 2 = v 2 * t 0 := by
    apply mul_left_cancel₀ u2
    linear_combination p
  have t1 : v 1 * t 2 = v 2 * t 1 := by
    apply mul_left_cancel₀ u2
    linear_combination q
  obtain ⟨k, k0, k1, k2⟩ := primitive_multiple v2 pv t0 t1
  have hk (j : Fin 3) : t j = v j * k := by
    fin_cases j
    · exact k0
    · exact k1
    · exact k2
  have factor (i j : Fin 3) : cofactor M i j = u i * v j * k := by
    rw [ht, hk, mul_assoc]
  refine ⟨k, ?_, factor⟩
  intro z
  exact nw (by rw [factor, z, mul_zero])

private theorem grid_cofactor_factorization {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ i j, cofactor (coreMatrix c) i j = weight d i * weight e j * k := by
  let M := coreMatrix c
  have ud : weight d 2 ≠ 0 := by
    change (d 2 : ℤ)^2 ≠ 0
    have := dp 2
    positivity
  have ve : weight e 2 ≠ 0 := by
    change (e 2 : ℤ)^2 ≠ 0
    have := ep 2
    positivity
  have left (j : Fin 3) :
      weight d 0 * M 0 j + weight d 1 * M 1 j + weight d 2 * M 2 j = 0 :=
    kernel_of_row_means fac ep rows j
  have transposeFac (i j : Fin 3) : h j i = e i * d j * c j i := by
    rw [fac, mul_comm (d j) (e i)]
  have right (i : Fin 3) :
      weight e 0 * M i 0 + weight e 1 * M i 1 + weight e 2 * M i 2 = 0 :=
    kernel_of_row_means transposeFac dp cols i
  have nw : cofactor M 2 2 ≠ 0 := core_minor_nonzero fac minor
  exact cofactor_factorization M (weight d) (weight e) ud ve
    (weighted_gcd_one dg (dodd 0)) (weighted_gcd_one eg (eodd 0)) left right nw

private theorem abs_weight_eq (d : Fin 3 → ℕ) (i : Fin 3) :
    |weight d i| = (if i = 1 then 2 else 1) * (d i : ℤ)^2 := by
  by_cases hi : i = 1
  · simp [weight, hi]
  · simp [weight, hi, abs_of_nonneg (sq_nonneg (d i : ℤ))]

private theorem weighted_bound {c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ}
    {C q : ℕ} {k : ℤ} (kn : k ≠ 0) (kd : (q : ℤ)^2 ∣ k)
    (co : ∀ i j, cofactor (coreMatrix c) i j = weight d i * weight e j * k)
    (i j : Fin 3) (capFirst : ∀ t, c (i + 1) t ≤ C)
    (capSecond : ∀ t, c (i + 2) t ≤ C) :
    (q : ℤ)^2 * |weight d i| * |weight e j| ≤ (C : ℤ)^4 := by
  obtain ⟨l, hl⟩ := kd
  have ln : l ≠ 0 := by
    intro z
    apply kn
    rw [hl, z, mul_zero]
  have major : |cofactor (coreMatrix c) i j| ≤ (C : ℤ)^4 :=
    abs_minor_bound (capFirst (j + 1)) (capSecond (j + 2))
      (capFirst (j + 2)) (capSecond (j + 1))
  calc
    _ ≤ (q : ℤ)^2 * |weight d i| * |weight e j| * |l| :=
      le_mul_of_one_le_right (by positivity) (Int.one_le_abs ln)
    _ = |cofactor (coreMatrix c) i j| := by
      rw [co, hl]
      simp only [abs_mul, abs_of_nonneg (sq_nonneg (q : ℤ))]
      ring
    _ ≤ _ := major

private theorem nat_le_square_of_int_sq {n C : ℕ}
    (h : (n : ℤ)^2 ≤ (C : ℤ)^4) : n ≤ C^2 := by
  have h' : n^2 ≤ (C^2)^2 := by
    rw [show (C^2)^2 = C^4 by ring]
    exact_mod_cast h
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h'

private theorem factor_bound_at {d e : Fin 3 → ℕ} {C q : ℕ} {i j : Fin 3}
    (bound : (q : ℤ)^2 * |weight d i| * |weight e j| ≤ (C : ℤ)^4) :
    q * (d i * e j) ≤ C^2 := by
  apply nat_le_square_of_int_sq
  have d_le : (d i : ℤ)^2 ≤ |weight d i| := by
    rw [abs_weight_eq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by split <;> decide)
  have e_le : (e j : ℤ)^2 ≤ |weight e j| := by
    rw [abs_weight_eq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by split <;> decide)
  push_cast
  calc
    _ = (q : ℤ)^2 * (d i : ℤ)^2 * (e j : ℤ)^2 := by ring
    _ ≤ _ := (mul_le_mul
      (mul_le_mul_of_nonneg_left d_le (sq_nonneg (q : ℤ))) e_le
      (sq_nonneg _) (by positivity)).trans bound

private theorem bounds_from_weights {d e : Fin 3 → ℕ} {C q : ℕ}
    (bound : ∀ i j, (q : ℤ)^2 * |weight d i| * |weight e j| ≤ (C : ℤ)^4) :
    (∀ i j, q * (d i * e j) ≤ C^2) ∧ (2 * q) * (d 1 * e 1) ≤ C^2 := by
  constructor
  · exact fun i j => factor_bound_at (bound i j)
  · apply nat_le_square_of_int_sq
    have hc := bound 1 1
    simp [abs_weight_eq] at hc
    push_cast
    convert hc using 1
    ring

/-- Each row factor times each column factor is bounded by the square of
the core entry bound. -/
theorem joint_factors_le_core_square {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ} {C : ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2)
    (cap : ∀ i j, c i j ≤ C) :
    ∀ i j, d i * e j ≤ C^2 := by
  obtain ⟨k, kn, co⟩ := grid_cofactor_factorization fac dp ep dg eg dodd eodd rows cols minor
  have bound := bounds_from_weights (q := 1) fun i j =>
    weighted_bound kn (by simp) co i j (cap (i + 1)) (cap (i + 2))
  simpa only [one_mul] using bound.1

private theorem scaled_grid_cofactor_factorization {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ} {q : ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2)
    (dvd_nw : (q : ℤ)^2 ∣ (c 0 0 : ℤ)^2 * (c 1 1 : ℤ)^2 - (c 0 1 : ℤ)^2 * (c 1 0 : ℤ)^2)
    (row_coprime : (d 2).Coprime (q^2)) (col_coprime : (e 2).Coprime (q^2)) :
    ∃ k : ℤ, k ≠ 0 ∧ (q : ℤ)^2 ∣ k ∧
      ∀ i j, cofactor (coreMatrix c) i j = weight d i * weight e j * k := by
  obtain ⟨k, kn, co⟩ := grid_cofactor_factorization fac dp ep dg eg dodd eodd rows cols minor
  have co2 := co 2 2
  change (c 0 0 : ℤ)^2 * (c 1 1 : ℤ)^2 - (c 0 1 : ℤ)^2 * (c 1 0 : ℤ)^2 =
    (d 2 : ℤ)^2 * (e 2 : ℤ)^2 * k at co2
  rw [co2] at dvd_nw
  have dc : IsCoprime ((q : ℤ)^2) ((d 2 : ℤ)^2) := by
    simpa only [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr row_coprime.symm).pow_right (n := 2)
  have ec : IsCoprime ((q : ℤ)^2) ((e 2 : ℤ)^2) := by
    simpa only [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr col_coprime.symm).pow_right (n := 2)
  have kd := (dc.mul_right ec).dvd_of_dvd_mul_left dvd_nw
  exact ⟨k, kn, kd, co⟩

/-- A square divisor of the northwest cofactor transfers to the common
integer multiplier when the two remaining line factors are coprime to it.
The two middle weights double the resulting bound's multiplier at the center. -/
theorem scaled_joint_factors_le_core_square {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ} {C q : ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2)
    (cap : ∀ i j, c i j ≤ C)
    (dvd_nw : (q : ℤ)^2 ∣ (c 0 0 : ℤ)^2 * (c 1 1 : ℤ)^2 - (c 0 1 : ℤ)^2 * (c 1 0 : ℤ)^2)
    (row_coprime : (d 2).Coprime (q^2)) (col_coprime : (e 2).Coprime (q^2)) :
    (∀ i j, q * (d i * e j) ≤ C^2) ∧ (2 * q) * (d 1 * e 1) ≤ C^2 := by
  obtain ⟨k, kn, kd, co⟩ := scaled_grid_cofactor_factorization fac dp ep dg eg dodd eodd
    rows cols minor dvd_nw row_coprime col_coprime
  exact bounds_from_weights fun i j => weighted_bound kn kd co i j (cap (i + 1)) (cap (i + 2))

/-- Bounds from only the two rows that enter the cofactors with missing row 2. -/
theorem scaled_last_row_factors_le_core_square {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ} {C q : ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2)
    (cap0 : ∀ j, c 0 j ≤ C) (cap1 : ∀ j, c 1 j ≤ C)
    (dvd_nw : (q : ℤ)^2 ∣ (c 0 0 : ℤ)^2 * (c 1 1 : ℤ)^2 - (c 0 1 : ℤ)^2 * (c 1 0 : ℤ)^2)
    (row_coprime : (d 2).Coprime (q^2)) (col_coprime : (e 2).Coprime (q^2)) :
    (∀ j, q * (d 2 * e j) ≤ C^2) ∧ 2 * (q * (d 2 * e 1))^2 ≤ C^4 := by
  obtain ⟨k, kn, kd, co⟩ := scaled_grid_cofactor_factorization fac dp ep dg eg dodd eodd
    rows cols minor dvd_nw row_coprime col_coprime
  have weights (j : Fin 3) : (q : ℤ)^2 * |weight d 2| * |weight e j| ≤ (C : ℤ)^4 :=
    weighted_bound kn kd co 2 j cap0 cap1
  refine ⟨fun j => factor_bound_at (weights j), ?_⟩
  have mid := weights 1
  simp [abs_weight_eq, show (2 : Fin 3) ≠ 1 by decide] at mid
  have mid' : (2 : ℤ) * ((q : ℤ) * ((d 2 : ℤ) * (e 1 : ℤ)))^2 ≤ (C : ℤ)^4 := by
    convert mid using 1
    ring
  exact_mod_cast mid'

/-- A nonzero northwest minor gives a cubic bound on every root in the
grid in terms of any common bound on the core entries. -/
theorem root_le_core_cube {h c : Fin 3 → Fin 3 → ℕ}
    {d e : Fin 3 → ℕ} {C : ℕ}
    (fac : ∀ i j, h i j = d i * e j * c i j)
    (dp : ∀ i, 0 < d i) (ep : ∀ j, 0 < e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2)) = 1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2)) = 1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2 + (h 2 j)^2 = 2 * (h 1 j)^2)
    (cols : ∀ i, (h i 0)^2 + (h i 2)^2 = 2 * (h i 1)^2)
    (minor : (h 0 0)^2 * (h 1 1)^2 ≠ (h 0 1)^2 * (h 1 0)^2)
    (cap : ∀ i j, c i j ≤ C) :
    ∀ i j, h i j ≤ C^3 := by
  have bound := joint_factors_le_core_square fac dp ep dg eg dodd eodd rows cols minor cap
  intro i j
  calc
    h i j = d i * e j * c i j := fac i j
    _ ≤ C^2 * C := Nat.mul_le_mul (bound i j) (cap i j)
    _ = C^3 := by ring

#print axioms joint_factors_le_core_square
#print axioms scaled_joint_factors_le_core_square
#print axioms scaled_last_row_factors_le_core_square
#print axioms root_le_core_cube

end CubeCoreMinors
