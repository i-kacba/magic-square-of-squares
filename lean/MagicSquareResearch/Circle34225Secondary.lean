import MagicSquareResearch.Circle34225LocalClasses
import MagicSquareResearch.Circle34225Joint

/-! Two smaller cubics receiving every oriented simultaneous nonbranch lift. -/
namespace Circle34225
open MagicSquareCircleVariableSplit MagicSquareCoupled

def SmallPoints : Prop := ∀ D x y : ℚ, (D=1 ∨ D=185) →
  y^2=x*(x-784*D)*(x-44217*D) → 44217*D<x → False

private theorem to_small (cert : SmallPoints) {d e t q r : ℚ}
    (classes : (d=1 ∧ e=1) ∨ (d=257 ∧ e=47545))
    (p : 0<L 4 13 t 1) (A : d*(L 13 4 t 1*L 4 13 t 1)=q^2) (B : L 17 9 t 1=e*r^2) : False := by
  let Z := (884*t)^2-272^2
  have U : Z=68^2*L 13 4 t 1 := by dsimp [Z,L]; ring
  have V : Z-145040=52^2*L 17 9 t 1 := by dsimp [Z,L]; ring
  have W : Z-8180145=221^2*L 4 13 t 1 := by dsimp [Z,L]; ring
  have G : Z*(Z-145040)*(Z-8180145)=(68*52*221)^2*(L 13 4 t 1*L 4 13 t 1)*L 17 9 t 1 := by
    rw [V,W,U]; ring
  rcases classes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply cert 185 Z (68*52*221*q*r) (Or.inr rfl)
    · rw [show (784*185:ℚ)=145040 by norm_num,show (44217*185:ℚ)=8180145 by norm_num,G,B]
      rw [one_mul] at A
      rw [A]; ring
    · linarith only [p,W]
  · apply cert 1 (Z/185) (68*52*221*q*r/185) (Or.inl rfl)
    · rw [show (Z/185-784*1)=(Z-145040)/185 by ring,show (Z/185-44217*1)=(Z-8180145)/185 by ring]
      rw [show Z/185*((Z-145040)/185)*((Z-8180145)/185)=Z*(Z-145040)*(Z-8180145)/185^3 by ring,G,B]
      rw [show (68*52*221*q*r/185)^2=(68*52*221)^2*q^2*r^2/185^2 by ring,←A]; ring
    · linarith only [p,W]

theorem oriented (cert : SmallPoints) {d : ℕ} (D : d=1 ∨ d=257) {m n : ℤ}
    (cp : IsCoprime m n) (nn : n≠0) (pos : 0<L 4 13 m n) (j : Joint d m n) : False := by
  have p : 0<L 17 9 m n := by unfold L at *; nlinarith only [pos,sq_nonneg n]
  have v : 0<L 9 17 m n := by unfold L at *; nlinarith only [pos,sq_nonneg n]
  obtain ⟨e,f,es,fs,ed,fd,sq,row,r,B⟩ := factors cp j p v
  obtain H := positive_classes D es fs ed fd sq row
  obtain ⟨q,A⟩ := j.1.exists_sq
  have nn' : (n:ℚ)≠0 := by exact_mod_cast nn
  have P : 0<L 4 13 (m:ℚ) n := by unfold L at *; exact_mod_cast pos
  have A' : (d:ℚ)*(L 13 4 (m:ℚ) n*L 4 13 (m:ℚ) n)=(q:ℚ)^2 := by
    unfold quartic at A; unfold L
    exact_mod_cast (show (d:ℤ)*(((13*m)^2-(4*n)^2)*((4*m)^2-(13*n)^2))=q^2 by linear_combination A)
  have B' : L 17 9 (m:ℚ) n=(e:ℚ)*(r:ℚ)^2 := by unfold L at *; exact_mod_cast B
  have scale (a b : ℚ) : L a b ((m:ℚ)/n) 1=L a b m n/(n:ℚ)^2 := by
    unfold L; field_simp [nn']
  apply to_small cert (d:=(d:ℚ)) (e:=(e:ℚ)) (q:=(q:ℚ)/n^2) (r:=(r:ℚ)/n)
    (t:=(m:ℚ)/n)
  · rcases H with ⟨h,k,_⟩|⟨h,k,_⟩ <;> simp [h,k]
  · rw [scale]; exact div_pos P (sq_pos_of_ne_zero nn')
  · rw [scale,scale,div_pow]; field_simp [nn']; linear_combination A'
  · rw [scale,div_pow]; linear_combination B'/(n:ℚ)^2

private def JointQ (d m n : ℚ) : Prop :=
  IsSquare (d*quartic 4 13 m n) ∧ IsSquare (d*partner 4 13 m n)

private theorem homogeneous (d m n k : ℚ) (j : JointQ d m n) : JointQ d (m*k) (n*k) := by
  obtain ⟨r,R⟩ := j.1.exists_sq
  obtain ⟨s,S⟩ := j.2.exists_sq
  exact ⟨(isSquare_iff_exists_sq _).mpr ⟨r*k^2,by unfold quartic at *; linear_combination k^4*R⟩,
    (isSquare_iff_exists_sq _).mpr ⟨s*k^2,by unfold partner quartic at *; linear_combination k^4*S⟩⟩

private theorem positive_oriented (cert : SmallPoints) {d : ℕ} (D : d=1 ∨ d=257)
    {m n : ℚ} (nn : n≠0) (pos : 0<L 4 13 m n) (j : JointQ d m n) : False := by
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
  have pos' : 0<L 4 13 (t.num:ℚ) (t.den:ℚ) := by
    rw [←a,←b,show L 4 13 (m*k) (n*k)=L 4 13 m n*k^2 by unfold L; ring]
    exact mul_pos pos (sq_pos_of_ne_zero kn)
  exact oriented cert D (Int.isCoprime_iff_gcd_eq_one.mpr (by change Nat.gcd t.num.natAbs t.den = 1; exact t.reduced))
    (by exact_mod_cast t.den_ne_zero) (by unfold L at *; exact_mod_cast pos') J'

private theorem positive (cert : SmallPoints) {d : ℕ} (D : d=1 ∨ d=257) {m n : ℚ}
    (mn : m≠0) (nn : n≠0) (nz : quartic 4 13 m n≠0) (j : JointQ d m n) : False := by
  have dp : 0<(d:ℚ) := by rcases D with h|h <;> rw [h] <;> norm_num
  have cp : 0<quartic 4 13 m n := by
    have H := j.1.nonneg
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right H dp) nz.symm
  have W : 0<L 13 4 m n*L 4 13 m n := by unfold L quartic at *; linarith only [cp]
  rcases (mul_pos_iff.mp W) with a|a
  · exact positive_oriented cert D nn a.2 j
  · have jp : JointQ d n m := by
      have A : quartic 4 13 n m=quartic 4 13 m n := by unfold quartic; ring
      have B : partner 4 13 n m=partner 4 13 m n := by unfold partner quartic; ring
      exact ⟨A ▸ j.1,B ▸ j.2⟩
    exact positive_oriented cert D mn (by unfold L at *; linarith only [a.1]) jp

theorem individual_of_small (cert : SmallPoints) {z w : ℚ} (circle : z^2+w^2=1) :
    corners (31824*w/34225) → z=0 ∨ w=0 := by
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
  have nonbranch : quartic (4:ℚ) 13 m n * partner (4:ℚ) 13 m n≠0 :=
    H ▸ pow_ne_zero _ (mul_ne_zero (mul_ne_zero hzw.1 (by norm_num [off])) hH)
  obtain ⟨d,hd,j⟩ := h.resolve_left hzw.1
  have J : JointQ (d:ℚ) (m:ℚ) n := by
    constructor
    · simpa only [quartic,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr j.1
    · simpa only [partner,quartic,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr j.2
  have base {d : ℕ} (D : d=1 ∨ d=257) (p : JointQ (d:ℚ) (m:ℚ) n) : False :=
    positive cert D (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp offn).1).1
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp offn).1).2 (mul_ne_zero_iff.mp nonbranch).1 p
  have rotate {d : ℕ} (D : d=1 ∨ d=257) (p : JointQ (-(d:ℚ)) (m:ℚ) n) : False := by
    have p' := (transport 4 13 (-(d:ℚ)) m n).mp p
    have e := (mul_ne_zero_iff.mp offn).2
    have m1 : (m:ℚ)+n≠0 := by intro h; exact e (by linear_combination ((n:ℚ)-m)*h)
    have n1 : (n:ℚ)-m≠0 := by intro h; exact e (by linear_combination ((n:ℚ)+m)*h)
    apply positive cert D m1 n1
    · rw [(rotation (4:ℚ) 13 m n).1]; exact neg_ne_zero.mpr (mul_ne_zero_iff.mp nonbranch).2
    · simpa only [JointQ,neg_neg] using p'
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact base (d:=1) (Or.inl rfl) J
  · exact rotate (d:=1) (Or.inl rfl) J
  · exact base (d:=257) (Or.inr rfl) J
  · exact rotate (d:=257) (Or.inr rfl) J

end Circle34225
