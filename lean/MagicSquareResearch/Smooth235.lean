import MagicSquareResearch.Smooth235Parameters

/-! The exact four values of a normalized opposite pair with smooth numerator. -/

namespace MagicSquareSmoothOffset

open MagicSquareOffsetUnits

private theorem offset_reflection (t : ℚ) (ht : 0<1+t) :
    offsetParam ((1-t)/(1+t))=offsetParam t := by
  have n0 : 1+t^2 ≠ 0 := by positivity
  have n1 : 1+((1-t)/(1+t))^2 ≠ 0 := by positivity
  unfold offsetParam
  field_simp [ht.ne', n0, n1]
  ring

private theorem opposite_parity_parameter {m n : ℕ} (hm : 0<m) (hmn : m<n)
    (co : m.Coprime n) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧ a%2≠b%2 ∧
      offsetParam ((a:ℚ)/b)=offsetParam ((m:ℚ)/n) := by
  by_cases same : m%2=n%2
  swap
  · exact ⟨m,n,hm,hmn,co,same,rfl⟩
  have nOdd : n%2=1 := by
    by_contra no
    have dN : 2∣n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have dM : 2∣m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact Nat.prime_two.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd dM dN)
  let a := (n-m)/2
  let b := (n+m)/2
  have A : 2*a=n-m := by dsimp [a]; omega
  have B : 2*b=n+m := by dsimp [b]; omega
  have eqAdd : b+a=n := by omega
  have eqSub : b-a=m := by omega
  have co' : a.Coprime b := by
    apply Nat.coprime_of_dvd'
    intro p pp pa pb
    have pn := eqAdd ▸ Nat.dvd_add pb pa
    have pm := eqSub ▸ Nat.dvd_sub pb pa
    exact (co.gcd_eq_one ▸ Nat.dvd_gcd pm pn)
  refine ⟨a,b,by omega,by omega,co',by omega,?_⟩
  have hn : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have aRat := congrArg (fun z : ℕ => (z:ℚ)) A
  push_cast [Nat.cast_sub hmn.le] at aRat
  have bRat : 2*(b:ℚ)=(n:ℚ)+(m:ℚ) := by exact_mod_cast B
  have n0 : (n:ℚ)≠0 := hn.ne'
  have br : (b:ℚ) ≠ 0 := by exact_mod_cast (show b≠0 by omega)
  have aeq : (a:ℚ)/b=(1-(m:ℚ)/n)/(1+(m:ℚ)/n) := by
    have pos : 0<1+(m:ℚ)/n := by positivity
    apply (div_eq_div_iff br pos.ne').mpr
    field_simp [n0]
    linear_combination ((n:ℚ)+(m:ℚ))*aRat/2 - ((n:ℚ)-(m:ℚ))*bRat/2
  rw [aeq]
  exact offset_reflection _ (by positivity)

/-- A positive offset below one with both opposite cells square and numerator
supported at 2, 3 and 5 takes one of these four values. -/
theorem smooth235_offset_cases {w : ℚ} (hw0 : 0<w) (hw1 : w<1)
    (hplus : IsSquare (1+w)) (hminus : IsSquare (1-w))
    (hs : Smooth235 w.num.natAbs) :
    w=24/25 ∨ w=240/289 ∨ w=120/169 ∨ w=720/1681 := by
  obtain ⟨x,hx⟩ := hplus.exists_sq
  obtain ⟨y,hy⟩ := hminus.exists_sq
  have hx' : |x|^2=1+w := by rw [sq_abs,←hx]
  have hy' : |y|^2=1-w := by rw [sq_abs,←hy]
  have hy0 : 0 < |y| := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro z
    rw [←z] at hy'
    linarith
  have hyx : |y| < |x| := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [hx',hy'] at hsq
    linarith
  obtain ⟨m,n,hm,hmn,co,hw,_⟩ := reduced_pair_parameter hy0 hyx hx' hy'
  obtain ⟨a,b,ha,hab,co',parity,reflect⟩ := opposite_parity_parameter hm hmn co
  rw [←reflect] at hw
  have smul : Smooth235 (a*b*(b-a)) := by
    intro p pp pd
    by_cases h : p=2
    · exact Or.inl h
    · apply hs p pp
      rw [hw]
      exact parameter_prime_dvd_offset_num pp h hab co' pd
  have sa : Smooth235 a := fun p pp pd =>
    smul p pp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd _) _)
  have sb : Smooth235 b := fun p pp pd =>
    smul p pp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pd _) _)
  have sd : Smooth235 (b-a) := fun p pp pd => smul p pp (dvd_mul_of_dvd_right pd _)
  have ss : Smooth235 (b+a) := by
    intro p pp pd
    by_cases h : p=2
    · exact Or.inl h
    · apply hs p pp
      rw [hw]
      exact sum_prime_dvd_offset_num pp h hab co' pd
  rcases smooth235_parameter_cases ha hab co' parity sa sb sd ss with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [offsetParam] at hw
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)
  · exact Or.inr (Or.inr (Or.inl hw))
  · exact Or.inr (Or.inr (Or.inr hw))

private theorem smooth_prime_product (i j k : ℕ) : Smooth235 (2^i*3^j*5^k) := by
  intro p pp pd
  rcases pp.dvd_mul.mp pd with prod|d
  · rcases pp.dvd_mul.mp prod with d|d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow d)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp (pp.dvd_of_dvd_pow d)))

/-- Each of the four normalized offsets satisfies all the one-pair conditions. -/
theorem smooth235_offset_iff {w : ℚ} :
    (0<w ∧ w<1 ∧ IsSquare (1+w) ∧ IsSquare (1-w) ∧ Smooth235 w.num.natAbs) ↔
      (w=24/25 ∨ w=240/289 ∨ w=120/169 ∨ w=720/1681) := by
  constructor
  · rintro ⟨h0,h1,hp,hm,hs⟩
    exact smooth235_offset_cases h0 h1 hp hm hs
  · rintro (rfl|rfl|rfl|rfl)
    · refine ⟨by norm_num,by norm_num,⟨7/5,by norm_num⟩,⟨1/5,by norm_num⟩,?_⟩
      rw [show (24/25:ℚ).num.natAbs=2^3*3^1*5^0 by decide +kernel]
      exact smooth_prime_product 3 1 0
    · refine ⟨by norm_num,by norm_num,⟨23/17,by norm_num⟩,⟨7/17,by norm_num⟩,?_⟩
      rw [show (240/289:ℚ).num.natAbs=2^4*3^1*5^1 by decide +kernel]
      exact smooth_prime_product 4 1 1
    · refine ⟨by norm_num,by norm_num,⟨17/13,by norm_num⟩,⟨7/13,by norm_num⟩,?_⟩
      rw [show (120/169:ℚ).num.natAbs=2^3*3^1*5^1 by decide +kernel]
      exact smooth_prime_product 3 1 1
    · refine ⟨by norm_num,by norm_num,⟨49/41,by norm_num⟩,⟨31/41,by norm_num⟩,?_⟩
      rw [show (720/1681:ℚ).num.natAbs=2^4*3^2*5^1 by decide +kernel]
      exact smooth_prime_product 4 2 1

#print axioms smooth235_offset_cases
#print axioms smooth235_offset_iff

end MagicSquareSmoothOffset
