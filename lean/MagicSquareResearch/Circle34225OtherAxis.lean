import MagicSquareResearch.Circle34225OtherJoint
import MagicSquareResearch.Circle34225OtherMaps

/-! Scale, permute and rotate one common quartic parameter into the positive chart. -/
namespace Circle34225Other
open Circle34225 (L)
open MagicSquareCircleVariableSplit MagicSquareCoupled

private def JointQ (d m n : ℚ) : Prop :=
  IsSquare (d*quartic 8 11 m n) ∧ IsSquare (d*partner 8 11 m n)

private theorem homogeneous (d m n k : ℚ) (j : JointQ d m n) : JointQ d (m*k) (n*k) := by
  obtain ⟨r,R⟩ := j.1.exists_sq
  obtain ⟨s,S⟩ := j.2.exists_sq
  exact ⟨(isSquare_iff_exists_sq _).mpr ⟨r*k^2,by unfold quartic at *; linear_combination k^4*R⟩,
    (isSquare_iff_exists_sq _).mpr ⟨s*k^2,by unfold partner quartic at *; linear_combination k^4*S⟩⟩

private theorem positive_oriented (c0 : NoSplit) (c1 : NoUpper) {d : ℕ} (D : d∈magnitudes)
    {m n : ℚ} (nn : n≠0) (pos : 0<L 3 19 m n) (j : JointQ d m n) : False := by
  let t := m/n
  let k := (t.den:ℚ)/n
  have kn : k≠0 := div_ne_zero (by exact_mod_cast t.den_ne_zero) nn
  have a : m*k=(t.num:ℚ) := by
    calc m*k=t*(t.den:ℚ) := by dsimp [t,k]; ring
         _ = _ := (div_eq_iff (by exact_mod_cast t.den_ne_zero : (t.den:ℚ)≠0)).mp t.num_div_den |>.symm
  have b : n*k=(t.den:ℚ) := by dsimp [k]; field_simp [nn]
  have J := homogeneous (d:ℚ) m n k j
  rw [a,b] at J
  have J' : Joint d t.num t.den := by
    constructor
    · apply Rat.isSquare_intCast_iff.mp
      simpa only [quartic,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] using J.1
    · apply Rat.isSquare_intCast_iff.mp
      simpa only [partner,quartic,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_ofNat] using J.2
  have pos' : 0<L 3 19 (t.num:ℚ) (t.den:ℚ) := by
    rw [←a,←b,show L 3 19 (m*k) (n*k)=L 3 19 m n*k^2 by unfold L; ring]
    exact mul_pos pos (sq_pos_of_ne_zero kn)
  exact oriented c0 c1 D (Int.isCoprime_iff_gcd_eq_one.mpr (by change Nat.gcd t.num.natAbs t.den = 1; exact t.reduced))
    (by exact_mod_cast t.den_ne_zero) (by unfold L at *; exact_mod_cast pos') J'

private theorem positive (c0 : NoSplit) (c1 : NoUpper) {d : ℕ} (D : d∈magnitudes) {m n : ℚ}
    (mn : m≠0) (nn : n≠0) (nz : partner 8 11 m n≠0) (j : JointQ d m n) : False := by
  have posd : ∀ i ∈ magnitudes, 0 < i := by decide +kernel
  have dp : 0<(d:ℚ) := by exact_mod_cast posd d D
  have cp : 0<partner 8 11 m n := by
    have H := j.2.nonneg
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right H dp) nz.symm
  have W : 0<L 19 3 m n*L 3 19 m n := by unfold L partner quartic at *; linarith only [cp]
  rcases (mul_pos_iff.mp W) with a|a
  · exact positive_oriented c0 c1 D nn a.2 j
  · have jp : JointQ d n m := by
      have A : quartic 8 11 n m=quartic 8 11 m n := by unfold quartic; ring
      have B : partner 8 11 n m=partner 8 11 m n := by unfold partner quartic; ring
      exact ⟨A ▸ j.1,B ▸ j.2⟩
    exact positive_oriented c0 c1 D mn (by unfold L at *; linarith only [a.1]) jp

theorem individual_of_small (c0 : NoSplit) (c1 : NoUpper) {z w : ℚ} (circle : z^2+w^2=1) :
    corners (20064*w/34225) → z=0 ∨ w=0 := by
  intro test
  obtain ⟨m,n,cp,par,H,h⟩ := common_parameter circle test
  by_contra! hzw
  have hH : ht (m:ℚ) n≠0 := by
    intro E
    obtain ⟨i,j,e⟩ := cp
    have Z := sq_eq_zero_iff.mp E
    have mz : m=0 := by exact_mod_cast (show (m:ℚ)=0 by nlinarith only [Z,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)])
    have nn : n=0 := by exact_mod_cast (show (n:ℚ)=0 by nlinarith only [Z,sq_nonneg (m:ℚ),sq_nonneg (n:ℚ)])
    simp [mz,nn] at e
  have offn : off (m:ℚ) n≠0 := by
    intro zero; rw [zero,mul_zero] at par
    exact mul_ne_zero (mul_ne_zero (by norm_num) hzw.2) hH par
  have nonbranch : quartic (8:ℚ) 11 m n * partner (8:ℚ) 11 m n≠0 :=
    H ▸ pow_ne_zero _ (mul_ne_zero (mul_ne_zero hzw.1 (by norm_num [off])) hH)
  obtain ⟨d,hd,j⟩ := h.resolve_left hzw.1
  have J : JointQ (d:ℚ) (m:ℚ) n := by
    constructor
    · simpa only [quartic,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr j.1
    · simpa only [partner,quartic,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr j.2
  have base {d : ℕ} (D : d∈magnitudes) (p : JointQ (d:ℚ) (m:ℚ) n) : False :=
    positive c0 c1 D (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp offn).1).1
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp offn).1).2 (mul_ne_zero_iff.mp nonbranch).2 p
  have rotate {d : ℕ} (D : d∈magnitudes) (p : JointQ (-(d:ℚ)) (m:ℚ) n) : False := by
    have p' := (transport 8 11 (-(d:ℚ)) m n).mp p
    have e := (mul_ne_zero_iff.mp offn).2
    have m1 : (m:ℚ)+n≠0 := by intro h; exact e (by linear_combination ((n:ℚ)-m)*h)
    have n1 : (n:ℚ)-m≠0 := by intro h; exact e (by linear_combination ((n:ℚ)+m)*h)
    apply positive c0 c1 D m1 n1
    · rw [(rotation (8:ℚ) 11 m n).2]; exact mul_ne_zero (by norm_num) (mul_ne_zero_iff.mp nonbranch).1
    · simpa only [JointQ,neg_neg] using p'
  rcases le_or_gt 0 d with H|H
  · have eq : (d.natAbs:ℚ)=(d:ℚ) := by rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg H]
    exact base hd (eq ▸ J)
  · have eq : -(d.natAbs:ℚ)=(d:ℚ) := by
      exact_mod_cast (show -(d.natAbs:ℤ)=d by rw [Int.natCast_natAbs,abs_of_neg H,neg_neg])
    exact rotate hd (eq ▸ J)

end Circle34225Other
