import MagicSquareResearch.BinaryTraceDescent

/-! A height estimate for duplication, independent of the twist parameter. -/
namespace BinaryTraceDescent
open WeierstrassCurve

def height (t : ℚ) : ℤ := max |t.num| (t.den:ℤ)

def dupNum {R : Type*} [CommRing R] (a b : R) : R :=
  a^4-4*a^2*b^2-8*a*b^3

def dupDen {R : Type*} [CommRing R] (a b : R) : R :=
  4*b*(a^3+b*(a+b)^2)

private theorem bezout_dup (a b : ℤ) :
    (12*a^2+8*a*b+28*b^2)*b*dupNum a b +
      (-3*a^3+a^2*b+10*a*b^2+23*b^3)*dupDen a b = 92*b^7 := by
  simp only [dupNum,dupDen]
  ring

private theorem scale_dvd_92 {a b k : ℤ} (cop : IsCoprime a b)
    (hu : k ∣ dupNum a b) (hv : k ∣ dupDen a b) : k ∣ 92 := by
  have bu : IsCoprime (dupNum a b) b := by
    obtain ⟨r,s,e⟩ := cop.pow_left (m:=4)
    refine ⟨r,s+r*(4*a^2*b+8*a*b^2),?_⟩
    dsimp [dupNum]
    linear_combination e
  have K : k ∣ 92*b^7 := by
    rw [← bezout_dup a b]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  exact ((bu.of_isCoprime_of_dvd_left hu).pow_right (n:=7)).dvd_of_dvd_mul_right K

private theorem arch_bound (t : ℚ) :
    (max |t| 1)^4 ≤ 2*max |dupNum t 1| |dupDen t 1| := by
  have N : dupNum t 1 = t^4-4*t^2-8*t := by simp [dupNum]
  have D : dupDen t 1 = 4*(t^3+(t+1)^2) := by simp [dupDen]
  rw [N,D]
  by_cases large : 4 ≤ |t|
  · rw [max_eq_left (by linarith : 1 ≤ |t|)]
    have r0 : 0 ≤ |t| := abs_nonneg _
    have E₁ : 4*|t|^2 ≤ |t|^4/4 := by
      have q : 16 ≤ |t|^2 := by nlinarith only [large, sq_nonneg (|t|-4)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sq_nonneg |t|)]
    have E₂ : 8*|t| ≤ |t|^4/4 := by
      have q : 32 ≤ |t|^3 := by
        have h : (4:ℚ)^3 ≤ |t|^3 := pow_le_pow_left₀ (by norm_num) large 3
        linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr q) r0]
    have E : t^4 = |t|^4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
    have Q : t^2 = |t|^2 := by rw [← abs_pow]; exact (abs_of_nonneg (sq_nonneg t)).symm
    have B : (max |t^4-4*t^2-8*t| |4*(t^3+(t+1)^2)|) ≥ t^4-4*t^2-8*t :=
      (le_abs_self _).trans (le_max_left ..)
    rw [← E, ← Q] at E₁
    rw [← E] at E₂ ⊢
    linarith only [B,E₁,E₂,le_abs_self t]
  · have far : |t| ≤ 4 := le_of_lt (lt_of_not_ge large)
    by_cases nonnegative : 0 ≤ t
    · rw [abs_of_nonneg nonnegative] at far ⊢
      have V : 4*(t^3+(t+1)^2) ≤ (max |t^4-4*t^2-8*t| |4*(t^3+(t+1)^2)|) :=
        (le_abs_self _).trans (le_max_right ..)
      by_cases small : t ≤ 1
      · rw [max_eq_right small]
        nlinarith only [V,pow_nonneg nonnegative 3,sq_nonneg t,nonnegative]
      · rw [max_eq_left (le_of_not_ge small)]
        nlinarith only [V,sq_nonneg (t+1),mul_nonneg (sub_nonneg.mpr far) (pow_nonneg nonnegative 3),
          pow_nonneg nonnegative 3]
    · let r := -t
      have R : |t| = r := abs_of_nonpos (le_of_not_ge nonnegative)
      have rp : 0 ≤ r := R ▸ abs_nonneg t
      have r4 : r ≤ 4 := R ▸ far
      have T : t = -r := by simp [r]
      rw [R,T]
      by_cases small : r ≤ 1
      · rw [max_eq_right small]
        by_cases quarter : r ≤ 1/4
        · have C : r^3 ≤ (1/4:ℚ)^3 := pow_le_pow_left₀ rp quarter 3
          have V : 4*((-r)^3+(-r+1)^2) ≤
              (max |(-r)^4-4*(-r)^2-8*(-r)| |4*((-r)^3+(-r+1)^2)|) :=
            (le_abs_self _).trans (le_max_right ..)
          nlinarith only [V,C,quarter,sq_nonneg r]
        · have U : (-r)^4-4*(-r)^2-8*(-r) ≤
              (max |(-r)^4-4*(-r)^2-8*(-r)| |4*((-r)^3+(-r+1)^2)|) :=
            (le_abs_self _).trans (le_max_left ..)
          nlinarith only [U,pow_nonneg rp 4,not_le.mp quarter,mul_nonneg rp (sub_nonneg.mpr small)]
      · have ge : 1 ≤ r := le_of_not_ge small
        rw [max_eq_left ge]
        have e1 : (r-1)^2 ≤ r*(r-1) := by linarith
        have e2 : r*(r-1) ≤ r^3/2 := by
          nlinarith only [mul_nonneg rp (sq_nonneg (r-1)),rp]
        have V : -(4*((-r)^3+(-r+1)^2)) ≤
            (max |(-r)^4-4*(-r)^2-8*(-r)| |4*((-r)^3+(-r+1)^2)|) :=
          (neg_le_abs _).trans (le_max_right ..)
        nlinarith only [e1,e2,V,mul_nonneg (sub_nonneg.mpr r4) (pow_nonneg rp 3)]

private theorem arch_homogeneous (a b : ℤ) (bp : 0 < b) :
    (max |a| b)^4 ≤ 2*max |dupNum a b| |dupDen a b| := by
  have B : (0:ℚ) < b := by exact_mod_cast bp
  have K := arch_bound ((a:ℚ)/b)
  have L : max |(a:ℚ)/b| 1 = (max |(a:ℚ)| (b:ℚ))/(b:ℚ) := by
    rw [abs_div,abs_of_pos B,← div_self B.ne' (a:= (b:ℚ)),max_div_div_right B.le]
  have U : dupNum ((a:ℚ)/b) 1 = (dupNum (a:ℚ) (b:ℚ))/(b:ℚ)^4 := by
    simp only [dupNum]
    field_simp
  have V : dupDen ((a:ℚ)/b) 1 = (dupDen (a:ℚ) (b:ℚ))/(b:ℚ)^4 := by
    simp only [dupDen]
    field_simp
  rw [L,U,V,div_pow,abs_div,abs_div,abs_of_pos (pow_pos B _),
    max_div_div_right (pow_nonneg B.le _),← mul_div_assoc] at K
  have K' := (div_le_div_iff_of_pos_right (pow_pos B 4)).mp K
  exact_mod_cast (show (max |(a:ℚ)| (b:ℚ))^4 ≤
      2*max |((dupNum a b:ℤ):ℚ)| |((dupDen a b:ℤ):ℚ)| by push_cast [dupNum,dupDen]; exact K')

private theorem dup_den_nonzero (t : ℚ) :
    dupDen t.num (t.den:ℤ) ≠ 0 := by
  intro dz
  have B : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have Z : dupDen (t.num:ℚ) (t.den:ℚ) = 0 := by
    simpa [dupDen] using congrArg (fun z : ℤ => (z:ℚ)) dz
  have eq : dupDen (t.num:ℚ) (t.den:ℚ) = 4*(t.den:ℚ)^4*(t^3+(t+1)^2) := by
    have C := congrArg (fun z : ℚ => z^3+(z+1)^2) (Rat.num_div_den t).symm
    rw [C]
    simp only [dupDen]
    field_simp
  rw [eq] at Z
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ B)) (normalized_cubic_no_root t)) Z

def dup (t : ℚ) : ℚ := (dupNum t.num (t.den:ℤ):ℤ)/(dupDen t.num (t.den:ℤ):ℤ)

/-- This constant works uniformly for the base curve and the twist. -/
theorem height_le_dup (t : ℚ) : height t ^ 4 ≤ 184 * height (dup t) := by
  let a := t.num
  let b := (t.den:ℤ)
  let u := dupNum a b
  let v := dupDen a b
  have bp : 0 < b := by dsimp [b]; exact_mod_cast t.den_pos
  have cp : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using t.reduced)
  obtain ⟨k,U,V⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den u (dup_den_nonzero t)
  change u = k*(dup t).num at U
  change v = k*((dup t).den:ℤ) at V
  have K := scale_dvd_92 cp (⟨_,U⟩ : k ∣ u) (⟨_,V⟩ : k ∣ v)
  have kb : |k| ≤ 92 := by
    have kd := Int.natAbs_dvd_natAbs.mpr K
    have kl : k.natAbs ≤ 92 := Nat.le_of_dvd (by decide : 0 < 92) kd
    rw [← Int.natCast_natAbs]
    exact_mod_cast kl
  have hu : |u| ≤ 92*height (dup t) := by
    rw [U,abs_mul]
    exact mul_le_mul kb (le_max_left ..) (abs_nonneg _) (by norm_num)
  have hv : |v| ≤ 92*height (dup t) := by
    rw [V,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((dup t).den:ℤ))]
    exact mul_le_mul kb (le_max_right ..) (by positivity) (by norm_num)
  have H := arch_homogeneous a b bp
  have M := max_le hu hv
  change height t ^ 4 ≤ 2*max |u| |v| at H
  linarith only [H,M]

theorem dup_eq_formula (t : ℚ) :
    dup t = dupNum t 1 / dupDen t 1 := by
  have B : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have nz : dupDen t 1 ≠ 0 := by
    simpa [dupDen] using normalized_cubic_no_root t
  have numCast : ((dupNum t.num (t.den:ℤ):ℤ):ℚ) =
      dupNum (t.num:ℚ) (t.den:ℚ) := by simp [dupNum]
  have denCast : ((dupDen t.num (t.den:ℤ):ℤ):ℚ) =
      dupDen (t.num:ℚ) (t.den:ℚ) := by simp [dupDen]
  unfold dup
  rw [numCast,denCast]
  apply (div_eq_div_iff _ nz).mpr
  · have U := congrArg (fun z : ℚ => dupNum z 1) (Rat.num_div_den t).symm
    have V := congrArg (fun z : ℚ => dupDen z 1) (Rat.num_div_den t).symm
    rw [U,V]
    simp only [dupNum,dupDen]
    field_simp
  · intro Z
    apply dup_den_nonzero t
    dsimp [dupDen] at Z ⊢
    exact_mod_cast Z

#print axioms height_le_dup
#print axioms dup_eq_formula
end BinaryTraceDescent

