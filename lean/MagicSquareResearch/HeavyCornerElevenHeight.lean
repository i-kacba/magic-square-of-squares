import MagicSquareResearch.HeavyCornerElevenArithmetic
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.NormNum.NatSqrt

/-! A height estimate and the finite descent base for X₁(11). -/
namespace HeavyCornerEleven
def height (t : ℚ) : ℤ := max |t.num| (t.den:ℤ)

def dupNum {R : Type*} [CommRing R] (a b : R) : R :=
  a^4-2*a*b^3+b^4

def dupDen {R : Type*} [CommRing R] (a b : R) : R :=
  b*(4*a^3-4*a^2*b+b^3)

private theorem bezout_dup (a b : ℤ) :
    (48*a^2-32*a*b-16*b^2)*b*dupNum a b +
      (-12*a^3-4*a^2*b+27*b^3)*dupDen a b = 11*b^7 := by
  simp only [dupNum,dupDen]
  ring

private theorem scale_dvd_11 {a b k : ℤ} (cop : IsCoprime a b)
    (hu : k ∣ dupNum a b) (hv : k ∣ dupDen a b) : k ∣ 11 := by
  have bu : IsCoprime (dupNum a b) b := by
    obtain ⟨r,s,e⟩ := cop.pow_left (m:=4)
    refine ⟨r,s-r*(b^3-2*a*b^2),?_⟩
    dsimp [dupNum]
    linear_combination e
  have K : k ∣ 11*b^7 := by
    rw [← bezout_dup a b]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  exact ((bu.of_isCoprime_of_dvd_left hu).pow_right (n:=7)).dvd_of_dvd_mul_right K

private theorem arch_bound (t : ℚ) :
    (max |t| 1)^4 ≤ 4*max |dupNum t 1| |dupDen t 1| := by
  let M := max |dupNum t 1| |dupDen t 1|
  change (max |t| 1)^4 ≤ 4*M
  have U : t^4-2*t+1 ≤ M := by
    simpa [M,dupNum] using
      (le_abs_self (dupNum t 1)).trans (le_max_left |dupNum t 1| |dupDen t 1|)
  have V : 4*t^3-4*t^2+1 ≤ M := by
    simpa [M,dupDen] using
      (le_abs_self (dupDen t 1)).trans (le_max_right |dupNum t 1| |dupDen t 1|)
  by_cases neg : t ≤ 0
  · rcases le_total |t| (1:ℚ) with s|s
    · rw [max_eq_right s]
      nlinarith only [U,neg,pow_nonneg (abs_nonneg t) 4,sq_nonneg (t^2)]
    · rw [max_eq_left s,← abs_pow,abs_of_nonneg (by positivity)]
      nlinarith only [U,neg,sq_nonneg (t^2)]
  have tp : 0 < t := lt_of_not_ge neg
  rw [abs_of_pos tp]
  by_cases large : 2 ≤ t
  · rw [max_eq_left (by linarith : 1 ≤ t)]
    have t3 : (2:ℚ)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) large 3
    nlinarith only [U,mul_nonneg tp.le (sub_nonneg.mpr t3),sq_nonneg (t^2)]
  by_cases s : t ≤ 1
  · rw [max_eq_right s]
    have J := mul_nonneg (sq_nonneg (3*t-2)) (show 0≤3*t+1 by positivity)
    nlinarith only [V,J]
  · have one : 1≤t := le_of_lt (lt_of_not_ge s)
    have two : t≤2 := le_of_lt (lt_of_not_ge large)
    rw [max_eq_left one]
    have b2 := pow_le_pow_left₀ tp.le two 2
    have b3 := pow_le_pow_left₀ tp.le two 3
    have E₁ : 0 ≤ (15-(t^3+t^2+t+1))*(t-1) := by
      exact mul_nonneg (by linarith) (sub_nonneg.mpr one)
    have E₂ : 0 ≤ (t^2-1)*(t-1) := by
      exact mul_nonneg (sub_nonneg.mpr (by nlinarith [sq_nonneg (t-1)])) (sub_nonneg.mpr one)
    nlinarith only [V,E₁,E₂,one]

private theorem arch_homogeneous (a b : ℤ) (bp : 0 < b) :
    (max |a| b)^4 ≤ 4*max |dupNum a b| |dupDen a b| := by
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
      4*max |((dupNum a b:ℤ):ℚ)| |((dupDen a b:ℤ):ℚ)| by push_cast [dupNum,dupDen]; exact K')

private theorem dup_den_nonzero (t : ℚ) :
    dupDen t.num (t.den:ℤ) ≠ 0 := by
  intro dz
  have B : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have Z : dupDen (t.num:ℚ) (t.den:ℚ) = 0 := by
    simpa [dupDen] using congrArg (fun z : ℤ => (z:ℚ)) dz
  have eq : dupDen (t.num:ℚ) (t.den:ℚ) = (t.den:ℚ)^4*(4*t^3-4*t^2+1) := by
    have C := congrArg (fun z : ℚ => 4*z^3-4*z^2+1) (Rat.num_div_den t).symm
    rw [C]
    simp only [dupDen]
    field_simp
  rw [eq] at Z
  exact (mul_ne_zero (pow_ne_zero _ B) (model_cubic_no_root t)) Z

def dup (t : ℚ) : ℚ := (dupNum t.num (t.den:ℤ):ℤ)/(dupDen t.num (t.den:ℤ):ℤ)

/-- Duplication lowers the height of any sufficiently large half-point. -/
theorem height_le_dup (t : ℚ) : height t ^ 4 ≤ 44 * height (dup t) := by
  let a := t.num
  let b := (t.den:ℤ)
  let u := dupNum a b
  let v := dupDen a b
  have bp : 0 < b := by dsimp [b]; exact_mod_cast t.den_pos
  have cp : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using t.reduced)
  obtain ⟨k,U,V⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den u (dup_den_nonzero t)
  change u = k*(dup t).num at U
  change v = k*((dup t).den:ℤ) at V
  have K := scale_dvd_11 cp (⟨_,U⟩ : k ∣ u) (⟨_,V⟩ : k ∣ v)
  have kb : |k| ≤ 11 := by
    have kd := Int.natAbs_dvd_natAbs.mpr K
    have kl : k.natAbs ≤ 11 := Nat.le_of_dvd (by decide : 0 < 11) kd
    rw [← Int.natCast_natAbs]
    exact_mod_cast kl
  have hu : |u| ≤ 11*height (dup t) := by
    rw [U,abs_mul]
    exact mul_le_mul kb (le_max_left ..) (abs_nonneg _) (by norm_num)
  have hv : |v| ≤ 11*height (dup t) := by
    rw [V,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((dup t).den:ℤ))]
    exact mul_le_mul kb (le_max_right ..) (by positivity) (by norm_num)
  have H := arch_homogeneous a b bp
  have M := max_le hu hv
  change height t ^ 4 ≤ 4*max |u| |v| at H
  linarith only [H,M]

theorem dup_eq_formula (t : ℚ) :
    dup t = dupNum t 1 / dupDen t 1 := by
  have B : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have nz : dupDen t 1 ≠ 0 := by
    simpa [dupDen] using model_cubic_no_root t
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


private def test (i : Fin 7) (j : Fin 3) : Prop :=
  let a := (i.val:ℤ)-3
  let b := (j.val:ℤ)+1
  let n := dupDen a b
  (Int.sqrt n)^2 = n → a=0 ∨ a=b

set_option maxHeartbeats 600000 in
private theorem small_table (i : Fin 7) (j : Fin 3) : test i j := by
  fin_cases i <;> fin_cases j <;> norm_num [test,dupDen,Int.sqrt,Int.toNat_of_nonpos]
  all_goals
    conv in (Int.toNat _) => whnf
    norm_num

theorem small_point {x z : ℚ} (h : z^2=4*x^3-4*x^2+1) (bound : height x ≤ 3) :
    x=0 ∨ x=1 := by
  let a := x.num
  let b := (x.den:ℤ)
  have Bp : 0 < b := by dsimp [b]; exact_mod_cast x.den_pos
  have B0 : (b:ℚ) ≠ 0 := by exact_mod_cast Bp.ne'
  have A : |a| ≤ 3 := (le_max_left ..).trans bound
  have D : b ≤ 3 := (le_max_right ..).trans bound
  have datum : ((z*(b:ℚ)^2)^2 : ℚ) = (dupDen a b:ℤ) := by
    rw [mul_pow,h]
    have P := congrArg (fun t : ℚ => 4*t^3-4*t^2+1) (Rat.num_div_den x).symm
    rw [P]
    simp only [a,b,dupDen,Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_mul,
      Int.cast_pow,Int.cast_ofNat] at B0 ⊢
    field_simp
  have sq : IsSquare ((dupDen a b:ℤ):ℚ) :=
    (isSquare_iff_exists_sq _).mpr ⟨_,datum.symm⟩
  have sq' : IsSquare (dupDen a b) := by
    have H := (Rat.isSquare_iff.mp sq).1
    rwa [Rat.num_intCast] at H
  obtain ⟨r,Hr⟩ := sq'
  have sr := (Int.exists_mul_self _).mp ⟨r,Hr.symm⟩
  let i : Fin 7 := ⟨(a+3).toNat,by have L := abs_le.mp A; omega⟩
  let j : Fin 3 := ⟨(b-1).toNat,by omega⟩
  have E : (i.val:ℤ)-3 = a := by dsimp [i]; have L := abs_le.mp A; omega
  have F : (j.val:ℤ)+1 = b := by dsimp [j]; omega
  have T := small_table i j
  dsimp only [test] at T
  rw [E,F] at T
  have X : x = (a:ℚ)/(b:ℚ) := (Rat.num_div_den x).symm
  rcases T (by simpa [pow_two] using sr) with H | H
  · left; rw [X,H]; norm_num
  · right
    rw [X,H]
    exact div_self B0

#print axioms small_point
#print axioms height_le_dup
#print axioms dup_eq_formula
end HeavyCornerEleven


