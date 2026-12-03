import MagicSquareResearch.Rank5544BridgeSymbols

/-! A constant, negative local tangent product for every primitive point
of the A-cover at 5. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def PrimitiveCoverAt (p : ℕ) (t : ℤ) (z : Fin 3 → ℤ) : Prop :=
  (t:ZMod p) ≠ 0 ∨ PrimitiveAt p z

private theorem residue_five (v : ℤ) : (v : ZMod 25).val % 5 = 0 ↔ (v : ZMod 5) = 0 := by
  rw [← ZMod.val_eq_zero]
  have h25 := ZMod.val_intCast (n:=25) v
  have h5 := ZMod.val_intCast (n:=5) v
  omega

private theorem test25a : ∀ t u v : ZMod 25, t.val % 5 = 0 →
    -2175183219209*t^2+85*u^2+671*v^2 = 0 → u.val % 5 = 0 ∧ v.val % 5 = 0 := by decide +kernel

private theorem test25b : ∀ t v w : ZMod 25, t.val % 5 = 0 →
    -55905842187041*t^2-671*v^2+57035*w^2 = 0 → w.val % 5 = 0 := by decide +kernel

private theorem unit_t_five {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classA (t^2) z)
    (prim : PrimitiveCoverAt 5 t z) : (t : ZMod 5) ≠ 0 := by
  intro ht
  have ha : -2175183219209*t^2+85*z 0^2+671*z 1^2 = 0 := by
    have hh := h.2.2
    change (0-2175183219209)*t^2+85*z 0^2-(-671)*z 1^2 = 0 at hh
    linear_combination hh
  have hb : -55905842187041*t^2-671*z 1^2+57035*z 2^2 = 0 := by
    have hc := h.1
    change (2175183219209-58081025406250)*t^2+(-671)*z 1^2-(-57035)*z 2^2=0 at hc
    linear_combination hc
  have ht25 := (residue_five t).mpr ht
  have aa := test25a t (z 0) (z 1) ht25 (by
    simpa using congrArg (fun n : ℤ => (n:ZMod 25)) ha)
  have bb := test25b t (z 1) (z 2) ht25 (by
    simpa using congrArg (fun n : ℤ => (n:ZMod 25)) hb)
  rcases prim with h0 | ⟨j,hj⟩
  · exact h0 ht
  · fin_cases j
    · exact hj ((residue_five _).mp aa.1)
    · exact hj ((residue_five _).mp aa.2)
    · exact hj ((residue_five _).mp bb)

private theorem reflect5 {a b c u v w t x y : ℤ} (ha : (a:ZMod 5) ≠ 0)
    (hu : (u:ZMod 5) ≠ 0) (ht : (t:ZMod 5) ≠ 0) (bc : -b*c ≠ 0)
    (vbc : vp 5 (-b*c) % 2 = 1) (P : a*u^2+b*v^2+c*w^2=0)
    (Q : a*t^2+b*x^2+c*y^2=0) (hn : a*u*t+b*v*x+c*w*y ≠ 0) :
    vp 5 (a*u*t+b*v*x+c*w*y) % 2 = if ((a*u*t+b*v*x+c*w*y:ℤ):ZMod 5) = 0 then 1 else 0 := by
  have h := tangent_parity_at_coordinate (p:=5) (show (↑(2:ℤ):ZMod 5) ≠ 0 by decide) ha bc P Q
    (by change ((u*t:ℤ):ZMod 5) ≠ 0; push_cast; exact mul_ne_zero hu ht) hn
  rwa [vbc] at h

private theorem unit_symbol_five (L k : ℤ) (hk : vp 5 k = 0) :
    hilbertFormula 5 L k =
      (if (unitPart 5 k % 5)^2 % 5 = 1 then (1:ℤ) else -1) ^ vp 5 L := by
  simp only [hilbertFormula,show (5:ℕ) ≠ 2 by decide,if_false,hk,pow_zero,mul_zero,
    zero_mul,Nat.cast_zero,mul_one]
  change 1 * _ = _
  rw [one_mul]
  norm_num

/-- The factor at five is -1 for an arbitrary primitive point of the A-cover
at which the three tangent values are nonzero. -/
theorem local_sign_A_five {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classA (t^2) z) (hp : PrimitiveCoverAt 5 t z)
    (hn : ∀ j, tangents t z j ≠ 0) :
    (∏ j : Fin 3, hilbertFormula 5 (tangents t z j) (classB j)) = -1 := by
  let L := tangents t z
  have ht := unit_t_five h hp
  have Q0 : -55905842187041*t^2 + (-671)*z 1^2 + 57035*z 2^2 = 0 := by
    have hh := h.1
    change (2175183219209-58081025406250)*t^2+(-671)*z 1^2-(-57035)*z 2^2=0 at hh
    linear_combination hh
  have Q2 : -2175183219209*t^2 + 85*z 0^2 + 671*z 1^2 = 0 := by
    have hh := h.2.2
    change (0-2175183219209)*t^2+85*z 0^2-(-671)*z 1^2=0 at hh
    linear_combination hh
  have v0 : vp 5 (L 0) % 2 = if (L 0:ZMod 5) = 0 then 1 else 0 :=
    reflect5 (u:=3) (v:=-1672739) (w:=204304) (by decide) (by decide) ht
      (by decide) (by decide +kernel) (by decide +kernel) Q0 (hn 0)
  have v2 : vp 5 (L 2) % 2 = if (L 2:ZMod 5) = 0 then 1 else 0 :=
    reflect5 (u:=-18) (v:=536239) (w:=-1006919) (by decide) (by decide) ht
      (by decide) (by decide +kernel) (by decide +kernel) Q2 (hn 2)
  have reduce0 : (L 0:ZMod 5) = (2:ZMod 5)*t + 4*(z 1:ZMod 5) := by
    change (((-55905842187041*3*t+(-671)*(-1672739)*z 1+57035*204304*z 2:ℤ):ZMod 5)) = _
    push_cast
    generalize (t:ZMod 5) = T
    generalize (z 1:ZMod 5) = U
    generalize (z 2:ZMod 5) = V
    revert T U V
    decide +kernel
  have reduce2 : (L 2:ZMod 5) = (2:ZMod 5)*t + (z 1:ZMod 5) := by
    change (((-2175183219209*(-18)*t+85*536239*z 0+671*(-1006919)*z 1:ℤ):ZMod 5)) = _
    push_cast
    generalize (t:ZMod 5) = T
    generalize (z 0:ZMod 5) = U
    generalize (z 1:ZMod 5) = V
    revert T U V
    decide +kernel
  have square : (t:ZMod 5)^2 + (z 1:ZMod 5)^2 = 0 := by
    have eq := congrArg (fun n : ℤ => (n:ZMod 5)) Q2
    push_cast at eq
    exact (by decide +kernel : ∀ T U V : ZMod 5,
      -2175183219209*T^2+85*U^2+671*V^2=0 → T^2+V^2=0) _ _ _ eq
  have par : (vp 5 (L 0)+vp 5 (L 2)) % 2 = 1 := by
    rw [reduce0] at v0
    rw [reduce2] at v2
    have test : ∀ t v : ZMod 5, t ≠ 0 → t^2+v^2 = 0 →
      (2*t+4*v=0 ∧ 2*t+v≠0) ∨ (2*t+4*v≠0 ∧ 2*t+v=0) := by decide +kernel
    rcases test _ _ ht square with hv | hv <;> simp [hv.1,hv.2] at v0 v2 <;> omega
  have kth (j : Fin 3) : vp 5 (classB j) = 0 := by fin_cases j <;> decide +kernel
  change (∏ j : Fin 3, hilbertFormula 5 (L j) (classB j)) = -1
  rw [Fin.prod_univ_three]
  simp only [unit_symbol_five _ _ (kth _)]
  have residues : ∀ j : Fin 3, (if (unitPart 5 (classB j) % 5)^2 % 5 = 1 then (1:ℤ) else -1) =
      (![-1,1,-1] : Fin 3 → ℤ) j := by decide +kernel
  rw [residues,residues,residues]
  change (-1:ℤ)^vp 5 (L 0) * 1^vp 5 (L 1) * (-1)^vp 5 (L 2) = -1
  rw [one_pow,mul_one,← pow_add]
  exact ((Nat.odd_iff.mpr par).neg_one_pow)

#print axioms local_sign_A_five

end MagicSquareRank5544

