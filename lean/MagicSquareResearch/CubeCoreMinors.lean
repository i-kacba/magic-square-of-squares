import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! Primitive integer kernels of the square core bound the two content axes. -/

namespace CubeCoreMinors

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
private def cross0 (M : Fin 3 → Fin 3 → ℤ) := M 1 0*M 2 1-M 1 1*M 2 0
private def cross1 (M : Fin 3 → Fin 3 → ℤ) := M 0 1*M 2 0-M 0 0*M 2 1
private def cross2 (M : Fin 3 → Fin 3 → ℤ) := M 0 0*M 1 1-M 0 1*M 1 0

private theorem kernel_proportions (M : Fin 3 → Fin 3 → ℤ) (a b c : ℤ)
    (H : ∀ j, a*M 0 j+b*M 1 j+c*M 2 j=0) :
    a*cross2 M=c*cross0 M ∧ b*cross2 M=c*cross1 M := by
  constructor
  · unfold cross2 cross0
    linear_combination M 1 1*H 0-M 1 0*H 1
  · unfold cross2 cross1
    linear_combination M 0 0*H 1-M 0 1*H 0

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
    cross2 (coreMatrix c)≠0 := by
  intro z
  apply minor
  have Z := sub_eq_zero.mp z
  unfold coreMatrix at Z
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

private theorem axis_le_core_square {h c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ} {C : ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (dp : ∀ i, 0<d i) (ep : ∀ j, 0<e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1) (odd : Odd (d 0))
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2)
    (cap : ∀ i j, c i j≤C) : ∀ i, d i≤C^2 := by
  let M := coreMatrix c
  have prim := weighted_gcd_one dg odd
  obtain ⟨P,Q⟩ := kernel_proportions M _ _ _ (kernel_of_row_means fac ep rows)
  have d2 : (d 2:ℤ)^2≠0 := by have := dp 2; positivity
  obtain ⟨t,X,Y,Z⟩ := primitive_multiple d2 prim P Q
  have nz := core_minor_nonzero fac minor
  have t0 : t≠0 := by
    intro h
    rw [h,mul_zero] at Z
    exact nz Z
  have bound {x k : ℤ} (E : x=k*t) (H : |x|≤(C:ℤ)^4) : |k|≤(C:ℤ)^4 := by
    rw [E,abs_mul] at H
    exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs t0)).trans H
  have C0 : |cross0 M| ≤ (C:ℤ)^4 := abs_minor_bound (cap 1 0) (cap 2 1) (cap 1 1) (cap 2 0)
  have C1 : |cross1 M| ≤ (C:ℤ)^4 := abs_minor_bound (cap 0 1) (cap 2 0) (cap 0 0) (cap 2 1)
  have C2 : |cross2 M| ≤ (C:ℤ)^4 := abs_minor_bound (cap 0 0) (cap 1 1) (cap 0 1) (cap 1 0)
  have d0le : (d 0:ℤ)^2≤(C:ℤ)^4 := by simpa [abs_of_nonneg (sq_nonneg (d 0:ℤ))] using bound X C0
  have d1le : (d 1:ℤ)^2≤(C:ℤ)^4 := by
    have H := bound Y C1
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤2*(d 1:ℤ)^2)] at H
    linarith [sq_nonneg (d 1:ℤ)]
  have d2le : (d 2:ℤ)^2≤(C:ℤ)^4 := by simpa [abs_of_nonneg (sq_nonneg (d 2:ℤ))] using bound Z C2
  intro i
  have A : (d i:ℤ)^2≤(C:ℤ)^4 := by
    fin_cases i
    · exact d0le
    · exact d1le
    · exact d2le
  have B : (d i)^2≤(C^2)^2 := by
    rw [show (C^2)^2=C^4 by ring]
    exact_mod_cast A
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp B

/-- Left and right primitive content vectors are bounded by the square of
the core entry bound, independently of their ratios. -/
theorem factors_le_core_square {h c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ} {C : ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (dp : ∀ i, 0<d i) (ep : ∀ j, 0<e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2))=1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2)
    (cols : ∀ i, (h i 0)^2+(h i 2)^2=2*(h i 1)^2)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2)
    (cap : ∀ i j, c i j≤C) :
    (∀ i, d i≤C^2) ∧ (∀ j, e j≤C^2) := by
  constructor
  · exact axis_le_core_square fac dp ep dg (dodd 0) rows minor cap
  · apply axis_le_core_square (h:=fun i j => h j i) (c:=fun i j => c j i)
      (fun i j => by rw [fac,mul_comm (d j) (e i)]) ep dp eg (eodd 0) cols
    · simpa only [mul_comm ((h 0 1)^2) ((h 1 0)^2)] using minor
    · exact fun i j => cap j i

/-- In a square root grid given by primitive odd axes and a bounded core,
a nonzero northwest minor gives the fifth-power bound on every root. -/
theorem root_le_core_fifth {h c : Fin 3 → Fin 3 → ℕ} {d e : Fin 3 → ℕ} {C : ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (dp : ∀ i, 0<d i) (ep : ∀ j, 0<e j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2))=1)
    (dodd : ∀ i, Odd (d i)) (eodd : ∀ j, Odd (e j))
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2)
    (cols : ∀ i, (h i 0)^2+(h i 2)^2=2*(h i 1)^2)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2)
    (cap : ∀ i j, c i j≤C) : ∀ i j, h i j≤C^5 := by
  obtain ⟨D,E⟩ := factors_le_core_square fac dp ep dg eg dodd eodd rows cols minor cap
  intro i j
  calc
    h i j = d i*e j*c i j := fac i j
    _ ≤ C^2*C^2*C := Nat.mul_le_mul (Nat.mul_le_mul (D i) (E j)) (cap i j)
    _ = _ := by ring


private theorem kernel_unique (M : Fin 3 → Fin 3 → ℤ)
    {a b c a' b' c' : ℤ} (ap : 0 < a) (ap' : 0 < a') (c0 : c≠0) (c0' : c'≠0)
    (prim : Int.gcd a (Int.gcd b c)=1) (prim' : Int.gcd a' (Int.gcd b' c')=1)
    (H : ∀ j, a*M 0 j+b*M 1 j+c*M 2 j=0)
    (H' : ∀ j, a'*M 0 j+b'*M 1 j+c'*M 2 j=0) (nz : cross2 M≠0) :
    a=a' ∧ b=b' ∧ c=c' := by
  obtain ⟨p,q⟩ := kernel_proportions M a b c H
  obtain ⟨p',q'⟩ := kernel_proportions M a' b' c' H'
  have A : a*c'=c*a' := by
    apply mul_right_cancel₀ nz
    linear_combination c'*p-c*p'
  have B : b*c'=c*b' := by
    apply mul_right_cancel₀ nz
    linear_combination c'*q-c*q'
  obtain ⟨t,ta,tb,tc⟩ := primitive_multiple c0 prim A B
  have A' : a'*c=c'*a := by linear_combination -A
  have B' : b'*c=c'*b := by linear_combination -B
  obtain ⟨t',ta',_,_⟩ := primitive_multiple c0' prim' A' B'
  have eq := le_antisymm (Int.le_of_dvd ap' ⟨t,ta⟩) (Int.le_of_dvd ap ⟨t',ta'⟩)
  have t1 : t=1 := by
    apply mul_left_cancel₀ ap.ne'
    rw [←ta,eq,mul_one]
  rw [t1,mul_one] at tb tc
  exact ⟨eq,tb.symm,tc.symm⟩

private theorem left_axis_unique {h h' c : Fin 3 → Fin 3 → ℕ}
    {d d' e e' : Fin 3 → ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (fac' : ∀ i j, h' i j=d' i*e' j*c i j)
    (dp : ∀ i, 0<d i) (dp' : ∀ i, 0<d' i) (ep : ∀ j, 0<e j) (ep' : ∀ j, 0<e' j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1)
    (dg' : Nat.gcd (d' 0) (Nat.gcd (d' 1) (d' 2))=1)
    (dodd : Odd (d 0)) (dodd' : Odd (d' 0))
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2)
    (rows' : ∀ j, (h' 0 j)^2+(h' 2 j)^2=2*(h' 1 j)^2)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2) :
    d=d' := by
  have ap : 0<(d 0:ℤ)^2 := by have := dp 0; positivity
  have ap' : 0<(d' 0:ℤ)^2 := by have := dp' 0; positivity
  have cp : (d 2:ℤ)^2≠0 := by have := dp 2; positivity
  have cp' : (d' 2:ℤ)^2≠0 := by have := dp' 2; positivity
  obtain ⟨A,B,C⟩ := kernel_unique (coreMatrix c) ap ap' cp cp'
    (weighted_gcd_one dg dodd) (weighted_gcd_one dg' dodd')
    (kernel_of_row_means fac ep rows) (kernel_of_row_means fac' ep' rows')
    (core_minor_nonzero fac minor)
  funext i
  apply Nat.pow_left_injective (by decide : 2≠0)
  fin_cases i
  · exact_mod_cast A
  · exact_mod_cast (show (d 1:ℤ)^2=(d' 1:ℤ)^2 by linarith only [B])
  · exact_mod_cast C

/-- At fixed core the two primitive positive content axes and the full
root grid are uniquely determined. Only the first factorization needs
the physical nonzero-minor hypothesis. -/
theorem reconstruction_unique {h h' c : Fin 3 → Fin 3 → ℕ}
    {d d' e e' : Fin 3 → ℕ}
    (fac : ∀ i j, h i j=d i*e j*c i j) (fac' : ∀ i j, h' i j=d' i*e' j*c i j)
    (dp : ∀ i, 0<d i) (dp' : ∀ i, 0<d' i) (ep : ∀ j, 0<e j) (ep' : ∀ j, 0<e' j)
    (dg : Nat.gcd (d 0) (Nat.gcd (d 1) (d 2))=1)
    (dg' : Nat.gcd (d' 0) (Nat.gcd (d' 1) (d' 2))=1)
    (eg : Nat.gcd (e 0) (Nat.gcd (e 1) (e 2))=1)
    (eg' : Nat.gcd (e' 0) (Nat.gcd (e' 1) (e' 2))=1)
    (dodd : ∀ i, Odd (d i)) (dodd' : ∀ i, Odd (d' i))
    (eodd : ∀ j, Odd (e j)) (eodd' : ∀ j, Odd (e' j))
    (rows : ∀ j, (h 0 j)^2+(h 2 j)^2=2*(h 1 j)^2)
    (rows' : ∀ j, (h' 0 j)^2+(h' 2 j)^2=2*(h' 1 j)^2)
    (cols : ∀ i, (h i 0)^2+(h i 2)^2=2*(h i 1)^2)
    (cols' : ∀ i, (h' i 0)^2+(h' i 2)^2=2*(h' i 1)^2)
    (minor : (h 0 0)^2*(h 1 1)^2 ≠ (h 0 1)^2*(h 1 0)^2) :
    d=d' ∧ e=e' ∧ h=h' := by
  have D := left_axis_unique fac fac' dp dp' ep ep' dg dg' (dodd 0) (dodd' 0) rows rows' minor
  have E : e=e' := by
    apply left_axis_unique (h:=fun i j => h j i) (h':=fun i j => h' j i) (c:=fun i j => c j i)
      (fun i j => by rw [fac,mul_comm (d j) (e i)])
      (fun i j => by rw [fac',mul_comm (d' j) (e' i)])
      ep ep' dp dp' eg eg' (eodd 0) (eodd' 0) cols cols'
    simpa only [mul_comm ((h 0 1)^2) ((h 1 0)^2)] using minor
  exact ⟨D,E,funext fun i => funext fun j => by rw [fac,fac',D,E]⟩

#print axioms reconstruction_unique

#print axioms factors_le_core_square
#print axioms root_le_core_fifth

end CubeCoreMinors
