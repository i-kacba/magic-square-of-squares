import MagicSquareResearch.EdgeCoupledQuarticsCover

/-! The first recovered test at a common denominator prime. -/
namespace MagicSquares.Witness.EdgeSieve

open SmoothEdge

private theorem numerator_unit (x : ℚ) {p : ℕ} (hp : p.Prime) (hd : p ∣ x.den) :
    (x.num : ZMod p) ≠ 0 := by
  intro h
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num p).mp h
  have dn : p ∣ x.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hn
  exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd dn hd)

private theorem cancel_square {F : Type*} [Field F] {x k : F}
    (hk : k ≠ 0) (sk : IsSquare k) (s : IsSquare (x*k)) : IsSquare x := by
  have q := s.div sk
  rwa [mul_div_cancel_right₀ _ hk] at q

private theorem first_test_signed {v t y : ℚ} (h : AffineCover upperCover (1309,85,385) v t y)
    (hy : y ≠ 0) (hs : IsSquare (50+2*(recovered t y).1)) :
    IsSquare (50+(t^2-247401)/|y|) := by
  let w := (t^2-247401)/|y|
  have abs_w : |w| = 2*(recovered t y).1 := by
    dsimp [w,recovered]
    rw [abs_div,abs_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
    field_simp
  have pos : 0 < 50+2*(recovered t y).1 := by unfold recovered; positivity
  have pair := (reconstructed_pairs hy h.2.2.1 h.2.2.2.1).1
  have e : (50+2*(recovered t y).1)*(50-2*(recovered t y).1)=(2*v)^2 := by
    linear_combination -4*pair
  have hm := (IsSquare.sq (2*v)).div hs
  rw [← e,mul_div_cancel_left₀ _ pos.ne'] at hm
  rcases le_or_gt 0 w with hp | hn
  · rw [←abs_w,abs_of_nonneg hp] at hs
    exact hs
  · rw [←abs_w,abs_of_neg hn,sub_neg_eq_add] at hm
    exact hm

/-- After the first recovered square test, each denominator prime admits
all four specified unit squares. This uses no second or third recovered test. -/
theorem first_test_denominator_units {v t y R S U : ℚ}
    (h : AffineCover upperCover (1309,85,385) v t y) (ht : t=1309*R^4)
    (q : CoupledQuartics R S U) (hs : IsSquare (50+2*(recovered t y).1))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ R.den) :
    ¬p ∣ 6545 ∧ p%8=1 ∧ IsSquare (5:ZMod p) ∧ IsSquare (7:ZMod p) ∧
      IsSquare (17:ZMod p) ∧ IsSquare (6545:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D : ℤ := R.den
  let M : ℤ := 1309*R.num^4
  let Y : ℤ := 6545*(R.num*S.num*U.num)^2
  have dd : (D:ℚ) ≠ 0 := by dsimp [D]; exact_mod_cast R.den_ne_zero
  have dd0 : (D:ZMod p)=0 := by
    dsimp [D]
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff R.den p).mpr hd
  have bad := coupled_denominator_prime q hp hd
  have unit {a : ℕ} (ha : a ∣ 6545) : (a:ZMod p) ≠ 0 :=
    fun e => bad (((ZMod.natCast_eq_zero_iff a p).mp e).trans ha)
  have a0 := numerator_unit R hp hd
  obtain ⟨dS,dU⟩ := coupled_common_denominator q
  have b0 := numerator_unit S hp (dS ▸ hd)
  have c0 := numerator_unit U hp (dU ▸ hd)
  have redY : (Y:ZMod p)=(6545:ZMod p)*((R.num:ZMod p)*(S.num:ZMod p)*(U.num:ZMod p))^2 := by
    push_cast [Y]
    rfl
  have Y0 : (Y:ZMod p) ≠ 0 := by
    rw [redY]
    exact mul_ne_zero (unit (by decide : (6545:ℕ) ∣ 6545))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero a0 b0) c0))
  have Yq : (Y:ℚ) ≠ 0 := by
    intro e
    have iz : Y=0 := by exact_mod_cast e
    exact Y0 (by rw [iz,Int.cast_zero])
  have Mq : t = (M:ℚ)/(D:ℚ)^4 := by
    rw [ht,← R.num_div_den]
    push_cast [M,D]
    rw [div_pow,mul_div_assoc]
  have eS := S.num_div_den.symm
  have eU := U.num_div_den.symm
  rw [←dS] at eS
  rw [←dU] at eU
  have e₁ : t+51=85*S^4 := by linear_combination ht+17*q.1
  have e₂ : t+4851=385*U^4 := by linear_combination ht+77*q.2
  have Yeq : (y*(D:ℚ)^6)^2=(Y:ℚ)^2 := by
    rw [mul_pow,h.2.2.1,e₁,e₂,ht,← R.num_div_den,eS,eU]
    push_cast [Y,D]
    field_simp
    ring
  have Ypd : 0 ≤ (Y:ℚ) := by push_cast [Y]; positivity
  have Yabs : |y| * (D:ℚ)^6=(Y:ℚ) := by
    have hp : 0 ≤ |y| * (D:ℚ)^6 := by dsimp [D]; positivity
    apply (sq_eq_sq₀ hp Ypd).mp
    rw [mul_pow,sq_abs,←mul_pow]
    exact Yeq
  have abs_eq : |y|=(Y:ℚ)/(D:ℚ)^6 := (eq_div_iff (pow_ne_zero _ dd)).mpr Yabs
  have hy : y ≠ 0 := by
    intro e
    simp [e] at Yabs
    exact Yq Yabs.symm
  let N := Y*(50*Y*D^2+M^2-247401*D^8)
  have num_eq : (N:ℚ)=((D:ℚ)*(Y:ℚ))^2*(50+(t^2-247401)/|y|) := by
    push_cast [N]
    rw [Mq,abs_eq]
    field_simp [dd,Yq]
    ring
  have sn : IsSquare N := by
    apply Rat.isSquare_intCast_iff.mp
    rw [num_eq]
    exact (IsSquare.sq _).mul (first_test_signed h hy hs)
  have redN : (N:ZMod p)=(Y:ZMod p)*((1309:ZMod p)*(R.num:ZMod p)^4)^2 := by
    push_cast [N,M]
    rw [dd0]
    ring
  have sprod := sn.map (Int.castRingHom (ZMod p))
  change IsSquare (N:ZMod p) at sprod
  rw [redN,redY] at sprod
  have multiplier_unit : (((R.num:ZMod p)*(S.num:ZMod p)*(U.num:ZMod p))^2*((1309:ZMod p)*(R.num:ZMod p)^4)^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero a0 b0) c0))
      (pow_ne_zero _ (mul_ne_zero (unit (by decide : (1309:ℕ) ∣ 6545)) (pow_ne_zero _ a0)))
  have s6545 : IsSquare (6545:ZMod p) := by
    apply cancel_square multiplier_unit ((IsSquare.sq _).mul (IsSquare.sq _))
    simpa only [mul_assoc] using sprod
  obtain ⟨h8,b,c,_,_,eb,ec⟩ := exact_edge_denominator_prime h ht q hp hd
  have s1309 : IsSquare (1309:ZMod p) := by
    rw [show (1309:ZMod p)=77*17 by norm_num,eb,ec]
    exact (isSquare_iff_exists_sq _).mpr ⟨5*b^2*c^2, by ring⟩
  have s5 : IsSquare (5:ZMod p) := by
    apply cancel_square (unit (by decide : (1309:ℕ) ∣ 6545)) s1309
    convert s6545 using 1
    norm_num
  have s17 : IsSquare (17:ZMod p) := by
    rw [ec]
    exact s5.mul ((isSquare_iff_exists_sq (c^4)).mpr ⟨c^2,by ring⟩)
  obtain ⟨r,er⟩ := h.2.2.2.2.1 3
  change t-49*1=((35:ℕ):ℚ)*r^2 at er
  norm_num only [mul_one,Nat.cast_ofNat] at er
  have s35m : IsSquare (35*(M-49*D^4)) := by
    apply Rat.isSquare_intCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨35*r*(D:ℚ)^2,?_⟩
    push_cast
    have e : (M:ℚ)=t*(D:ℚ)^4 := (eq_div_iff (pow_ne_zero _ dd)).mp Mq |>.symm
    linear_combination 35*(D:ℚ)^4*er+35*e
  have sm := s35m.map (Int.castRingHom (ZMod p))
  change IsSquare ((35*(M-49*D^4):ℤ):ZMod p) at sm
  have factor : ((35*(M-49*D^4):ℤ):ZMod p)=(7:ZMod p)*(5*1309*(R.num:ZMod p)^4) := by
    push_cast [M]
    rw [dd0]
    ring
  rw [factor] at sm
  have s7 : IsSquare (7:ZMod p) :=
    cancel_square (mul_ne_zero (mul_ne_zero (unit (by decide : (5:ℕ) ∣ 6545))
      (unit (by decide : (1309:ℕ) ∣ 6545))) (pow_ne_zero _ a0))
      ((s5.mul s1309).mul ((isSquare_iff_exists_sq _).mpr ⟨(R.num:ZMod p)^2, by ring⟩)) sm
  exact ⟨bad,h8,s5,s7,s17,s6545⟩

#print axioms first_test_denominator_units

end MagicSquares.Witness.EdgeSieve
