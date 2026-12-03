import MagicSquareResearch.Rank5544BridgePairing

/-! Dyadic tangent factors on the two primitive diagonal covers. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

private theorem val_one {x : ℤ} (h : x % 4 = 2) : vp 2 x = 1 := by
  have two : (2:ℤ)^1 ∣ x := by norm_num; omega
  have four : ¬ (2:ℤ)^2 ∣ x := by norm_num; omega
  have a := (padicValInt_dvd_iff (p:=2) 1 x).mp two
  have b := mt (padicValInt_dvd_iff (p:=2) 2 x).mpr four
  change padicValInt 2 x = 1
  omega

private theorem reflect_two {a b c u v w x y z : ℤ}
    (P : a*u^2+b*v^2+c*w^2=0) (Q : a*x^2+b*y^2+c*z^2=0)
    (aux : (a*u*x)%2=1) (bc : (-b*c)%2=1)
    (hn : a*u*x+b*v*y+c*w*z≠0) (hl : (a*u*x+b*v*y+c*w*z)%2=0) :
    vp 2 (a*u*x+b*v*y+c*w*z) % 2 = 1 := by
  let L := a*u*x+b*v*y+c*w*z
  let R := L-2*(a*u*x)
  let D := v*z-w*y
  change L ≠ 0 at hn
  change L % 2 = 0 at hl
  change vp 2 L % 2 = 1
  by_cases h4 : L % 4 = 2
  · rw [val_one h4]
  have r4 : R % 4 = 2 := by dsimp [R]; omega
  have rn : R ≠ 0 := by omega
  have bn : -b*c ≠ 0 := by omega
  have eq : L*R = (-b*c)*D^2 := by
    dsimp [R,L,D]
    linear_combination (b*y^2+c*z^2)*P-a*u^2*Q
  have dn : D ≠ 0 := fun ez => mul_ne_zero hn rn (by simpa [ez] using eq)
  have vv := congrArg (padicValInt 2) eq
  change padicValInt 2 (L*R) = padicValInt 2 ((-b*c)*D^2) at vv
  rw [padicValInt.mul hn rn,padicValInt.mul bn (pow_ne_zero _ dn),pow_two,
    padicValInt.mul dn dn] at vv
  have bv : padicValInt 2 (-b*c) = 0 := padicValInt.eq_zero_of_not_dvd (by change ¬ (2:ℤ) ∣ -b*c; omega)
  change vp 2 L + vp 2 R = padicValInt 2 (-b*c) + (vp 2 D+vp 2 D) at vv
  rw [bv,val_one r4] at vv
  omega

private theorem bit8 (n : ℤ) : ((n:ZMod 8).val : ℤ) % 2 = n % 2 := by
  rw [ZMod.val_intCast]
  omega

theorem cover_bits {r : Bool} {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations (triple r) (t^2) z) (cp : IsCoprime (z 0) t) :
    t % 2 = 0 ∧ z 0 % 2 = 1 ∧ z 1 % 2 = 1 ∧ z 2 % 2 = 1 := by
  have cop : ¬ (t%2=0 ∧ z 0%2=0) := by
    rintro ⟨ta,za⟩
    have hu := cp.isUnit_of_dvd' (show (2:ℤ) ∣ z 0 by omega) (show (2:ℤ) ∣ t by omega)
    exact (by decide : ¬ (2:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp hu)
  have test : ∀ (r : Bool) (t u v w : ZMod 8),
      ¬ ((t.val:ℤ)%2=0 ∧ (u.val:ℤ)%2=0) →
      (roots 2:ZMod 8)*t^2+(triple r 2:ZMod 8)*w^2-(triple r 0:ZMod 8)*u^2=0 →
      -(roots 1:ZMod 8)*t^2+(triple r 0:ZMod 8)*u^2-(triple r 1:ZMod 8)*v^2=0 →
      (t.val:ℤ)%2=0 ∧ (u.val:ℤ)%2=1 ∧ (v.val:ℤ)%2=1 ∧ (w.val:ℤ)%2=1 := by decide +kernel
  have eq1 := congrArg (fun n : ℤ => (n:ZMod 8)) h.2.1
  have eq2 := congrArg (fun n : ℤ => (n:ZMod 8)) h.2.2
  have z0 : roots 0 = 0 := rfl
  have hh := test r t (z 0) (z 1) (z 2) (by simpa only [bit8] using cop)
    (by simpa [z0] using eq1) (by simpa [z0] using eq2)
  simpa only [bit8] using hh

private theorem symbol_two {k : ℤ} (hk : vp 2 k=0) (hv : (unitPart 2 k-1)/2%2=0)
    (x : ℤ) : hilbertFormula 2 x k =
    if ((vp 2 x:ℤ)*((unitPart 2 k^2-1)/8))%2=0 then 1 else -1 := by
  change (if (((unitPart 2 x-1)/2)*((unitPart 2 k-1)/2)+(vp 2 x:ℤ)*((unitPart 2 k^2-1)/8)+
    (vp 2 k:ℤ)*((unitPart 2 x^2-1)/8))%2=0 then (1:ℤ) else -1)=_
  rw [hk]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  congr 1
  rw [Int.add_emod,Int.mul_emod ((unitPart 2 x-1)/2),hv]
  simp

/-- At two both orders test only the parity of the first and third tangent valuations. -/
private theorem two_formula (r : Bool) (t : ℤ) (z : Fin 3 → ℤ) :
    localProduct r 2 t z = if (vp 2 (tangent r t z 0)+vp 2 (tangent r t z 2))%2=0
      then 1 else -1 := by
  unfold localProduct
  rw [Fin.prod_univ_three]
  have h0 : ∀ r i, vp 2 (triple r i)=0 := by decide +kernel
  have h1 : ∀ r i, ((unitPart 2 (triple r i)-1)/2)%2=0 := by decide +kernel
  simp only [symbol_two (h0 _ _) (h1 _ _)]
  have ds : ∀ r i, ((unitPart 2 (triple r i)^2-1)/8)%2=(![1,0,1] : Fin 3 → ℤ) i := by
    decide +kernel
  conv_lhs => simp only [Int.mul_emod _ ((unitPart _ _ ^2-1)/8),ds]
  change ((if ((vp 2 (tangent r t z 0):ℤ)%2*1)%2=0 then (1:ℤ) else -1)*(if ((vp 2 (tangent r t z 1):ℤ)%2*0)%2=0 then 1 else -1)*(if ((vp 2 (tangent r t z 2):ℤ)%2*1)%2=0 then 1 else -1)) = _
  simp only [mul_zero,Int.zero_emod,if_true,mul_one,Int.emod_emod]
  split_ifs <;> norm_num <;> omega

theorem local_sign_A_two {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classA (t^2) z) (tn : t≠0) (cp : IsCoprime (z 0) t) :
    localProduct false 2 t z = -1 := by
  obtain ⟨te,uo,vo,wo⟩ := cover_bits (r:=false) h cp
  have hn := tangent_nonzero (r:=false) tn h
  have e0 : tangent false t z 0 = (-671)*(-1672739)*(z 1)+(-(-57035))*204304*(z 2)+(-55905842187041)*3*t := by
    change (-55905842187041)*3*t+(-671)*(-1672739)*(z 1)+(-(-57035))*204304*(z 2) = _
    ring
  have v0 : vp 2 (tangent false t z 0)=0 := by
    rw [e0]
    apply padicValInt.eq_zero_of_not_dvd
    change ¬ (2:ℤ) ∣ _
    omega
  have e2 : tangent false t z 2 = 85*536239*(z 0)+(-(-671))*(-1006919)*(z 1)+(-2175183219209)*(-18)*t := by
    change (-2175183219209)*(-18)*t+85*536239*(z 0)+(-(-671))*(-1006919)*(z 1) = _
    ring
  have v2 : vp 2 (tangent false t z 2)%2=1 := by
    rw [e2]
    apply reflect_two (by decide +kernel)
    · have eq := h.2.2
      change (-2175183219209)*t^2 + 85*(z 0)^2 - (-671)*(z 1)^2=0 at eq
      linear_combination eq
    · omega
    · decide +kernel
    · simpa only [e2] using hn 2
    · omega
  rw [two_formula]
  split_ifs <;> first | rfl | omega

#print axioms local_sign_A_two

theorem local_sign_B_two {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classB (t^2) z) (tn : t≠0) (cp : IsCoprime (z 0) t) :
    localProduct true 2 t z = 1 := by
  obtain ⟨te,uo,vo,wo⟩ := cover_bits (r:=true) h cp
  have hn := tangent_nonzero (r:=true) tn h
  have e0 : tangent true t z 0 = 44516641*(-12769)*(z 1)+(-4453)*(-1085365)*(z 2)+(-55905842187041)*6*t := by
    change (-55905842187041)*6*t+44516641*(-12769)*(z 1)+(-4453)*(-1085365)*(z 2) = _
    ring
  have v0 : vp 2 (tangent true t z 0)%2=1 := by
    rw [e0]
    apply reflect_two (by decide +kernel)
    · have eq := h.1
      change (-55905842187041)*t^2 + 44516641*(z 1)^2 - 4453*(z 2)^2=0 at eq
      linear_combination eq
    · omega
    · decide +kernel
    · simpa only [e0] using hn 0
    · omega
  have e2 : tangent true t z 2 = 9997*115989*(z 0)+(-44516641)*1681*(z 1)+(-2175183219209)*(-2)*t := by
    change (-2175183219209)*(-2)*t+9997*115989*(z 0)+(-44516641)*1681*(z 1) = _
    ring
  have v2 : vp 2 (tangent true t z 2)%2=1 := by
    rw [e2]
    apply reflect_two (by decide +kernel)
    · have eq := h.2.2
      change (-2175183219209)*t^2 + 9997*(z 0)^2 - 44516641*(z 1)^2=0 at eq
      linear_combination eq
    · omega
    · decide +kernel
    · simpa only [e2] using hn 2
    · omega
  rw [two_formula]
  split_ifs <;> first | rfl | omega

#print axioms local_sign_B_two

end MagicSquareRank5544

