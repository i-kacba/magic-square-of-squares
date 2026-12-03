import MagicSquareResearch.ThreePrimeBinaryPhysical
import MagicSquareResearch.NoncongruentAxisFermat

/-! A common exclusion for two disjoint phase blocks and their sum and difference. -/
namespace ThreePrimeResidual.Physical.Binary

def MidRelation (m base plus minus : ℤ) := PM (m*base) (plus+minus) ∨ PM (m*base) (plus-minus)

private theorem fourth_coprime {B : G} (pB : EFEComposite.Primitive B) (oB : Odd (normZ B)) :
    IsCoprime ((normZ B)^2) (B^4).im := by
  let V := B^4
  have P : IsCoprime V.re V.im := Int.isCoprime_iff_gcd_eq_one.mpr (EFEComposite.primitive_pow pB oB 4)
  have C : IsCoprime (normZ V) V.im := by
    change IsCoprime (V.re^2+V.im^2) V.im
    simpa only [sq V.im] using (show IsCoprime (V.re^2) V.im from P.pow_left).add_mul_right_left V.im
  rw [show normZ V=(normZ B)^4 from normZ_pow ..] at C
  exact C.symm.of_isCoprime_of_dvd_right (pow_dvd_pow _ (by decide)) |>.symm

/-- All four signs are allowed. A triple (U,UV,U/V) cannot have a 111
relation, or a 211 relation with U doubled, for one-sided primitive blocks. -/
theorem midpoint_excluded {A B : G} (pA : EFEComposite.Primitive A) (pB : EFEComposite.Primitive B)
    (oA : Odd (normZ A)) (oB : Odd (normZ B)) (a : 1<normZ A) (b : 1<normZ B)
    {m : ℤ} (hm : m=1 ∨ m=2) :
    ¬MidRelation m (offset (A^2*((normZ B:G)))) (offset ((A*B)^2)) (offset ((A*star B)^2)) := by
  let U := A^4
  let V := B^4
  let D := (normZ B)^2
  have bigD : 0<D := sq_pos_of_pos (by omega)
  have OD : Odd D := oB.pow
  have UN : U.re^2+U.im^2=(normZ A)^4 := normZ_pow A 4
  have VN : V.re^2+V.im^2=D^2 := by
    change normZ (B^4)=((normZ B)^2)^2
    rw [normZ_pow]; ring
  obtain ⟨_,ui⟩ := EFEComposite.pow_off_axes pA oA a (by decide : 0<4)
  obtain ⟨_,vi⟩ := EFEComposite.pow_off_axes pB oB b (by decide : 0<4)
  change U.im≠0 at ui
  change V.im≠0 at vi
  have uiPos := abs_pos.mpr ui
  have base : offset (A^2*(normZ B:G))=U.im*D := by
    simp only [offset,mul_pow,←pow_mul,U,D,←Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,mul_zero,zero_add]
  have sum : offset ((A*B)^2)+offset ((A*star B)^2)=2*U.im*V.re := by
    simp [offset,←pow_mul,mul_pow,←star_pow,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,U,V]
    ring
  have sub : offset ((A*B)^2)-offset ((A*star B)^2)=2*U.re*V.im := by
    simp [offset,←pow_mul,mul_pow,←star_pow,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star,U,V]
    ring
  have mp : 0 < m := by rcases hm with h|h <;> omega
  intro H
  rcases H with H|H
  · have E := abs_eq_abs.mpr H
    rw [base,sum] at E
    simp only [abs_mul,abs_of_pos mp,abs_of_pos bigD,abs_of_pos (by decide : (0:ℤ)<2)] at E
    have Q : m*D=2*|V.re| := by
      apply mul_left_cancel₀ (abs_ne_zero.mpr ui)
      linear_combination E
    rcases hm with h|h
    · rw [h,one_mul] at Q
      obtain ⟨k,K⟩ := OD
      omega
    · rw [h] at Q
      have R : D=|V.re| := by omega
      have E' := congrArg (·^2) R
      simp only [sq_abs] at E'
      nlinarith only [VN,E',sq_pos_of_ne_zero vi]
  · have E := abs_eq_abs.mpr H
    rw [base,sub] at E
    simp only [abs_mul,abs_of_pos mp,abs_of_pos bigD,abs_of_pos (by decide : (0:ℤ)<2)] at E
    have Ucop : IsCoprime |U.re| |U.im| := by
      simpa only [IsCoprime.abs_left_iff,IsCoprime.abs_right_iff] using (Int.isCoprime_iff_gcd_eq_one.mpr (EFEComposite.primitive_pow pA oA 4) :
        IsCoprime U.re U.im)
    have Vcop : IsCoprime D |V.im| := (fourth_coprime pB oB).abs_right
    have two : IsCoprime D 2 := Int.isCoprime_two_right.mpr OD
    obtain ⟨k,ck,e⟩ : ∃ k : ℤ, IsCoprime D k ∧ |U.im| * D=|U.re| * (k*|V.im|) := by
      rcases hm with h|h
      · exact ⟨2,two,by rw [h] at E; linarith⟩
      · exact ⟨1,isCoprime_one_right,by rw [h] at E; linarith⟩
    have d1 : |U.re| ∣ D := Ucop.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_right ..)
    have d2 : D ∣ |U.re| := (ck.mul_right Vcop).dvd_of_dvd_mul_right
      (by rw [←e]; exact dvd_mul_left ..)
    have abs : |U.re|=D := le_antisymm (Int.le_of_dvd bigD d1) (Int.le_of_dvd
      (by by_contra! h; have z := le_antisymm h (abs_nonneg U.re); rw [z,zero_dvd_iff] at d1; omega) d2)
    have Q := congrArg (·^2) abs
    simp only [sq_abs] at Q
    have eq : (normZ B)^4+U.im^2=(normZ A)^4 := by dsimp [D] at Q; linear_combination UN-Q
    have lt : (normZ B)^4<(normZ A)^4 := by nlinarith only [eq,sq_pos_of_ne_zero ui]
    apply MagicSquareNoncongruentAxis.fourth_power_difference_not_square
      (a:=((normZ B:ℤ):ℚ)) (b:=((normZ A:ℤ):ℚ)) (by exact_mod_cast (show normZ B≠0 by omega))
      (by exact_mod_cast lt)
    exact (isSquare_iff_exists_sq _).mpr ⟨(U.im:ℚ),by exact_mod_cast (show
      (normZ A)^4-(normZ B)^4=U.im^2 by linarith)⟩

#print axioms midpoint_excluded
end ThreePrimeResidual.Physical.Binary
