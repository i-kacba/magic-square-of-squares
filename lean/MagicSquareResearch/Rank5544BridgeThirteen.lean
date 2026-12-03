import MagicSquareResearch.Rank5544BridgePairing

/-! A direct obstruction factor on the reverse cover at thirteen. -/
namespace MagicSquareRank5544

open MagicSquareCorner5544

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem ramified_conic {A B C t u v : ℤ} (hB : (B : ZMod 13) ≠ 0)
    (hC : (C : ZMod 13) ≠ 0) (h : A*t^2+13*B*u^2+C*v^2=0) (ht : (t:ZMod 13)=0) :
    (u:ZMod 13)=0 ∧ (v:ZMod 13)=0 := by
  have eh := congrArg (fun n : ℤ => (n:ZMod 13)) h
  push_cast at eh
  have pz : (13:ZMod 13) = 0 := by decide
  simp [ht,pz,hC] at eh
  refine ⟨?_,eh⟩
  obtain ⟨r,et⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t 13).mp ht
  obtain ⟨s,ev⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 13).mp eh
  rw [et,ev] at h
  have div : 13*A*r^2+B*u^2+13*C*s^2=0 := by
    have eq : 13*(13*A*r^2+B*u^2+13*C*s^2)=0 := by
      norm_num at h
      linear_combination h
    exact (mul_eq_zero.mp eq).resolve_left (by decide)
  have red := congrArg (fun n : ℤ => (n:ZMod 13)) div
  push_cast at red
  simpa [pz,hB] using red

private theorem unit_symbol_thirteen (L k : ℤ) (hk : vp 13 k = 0) :
    hilbertFormula 13 L k =
      (if (unitPart 13 k % 13)^6 % 13 = 1 then (1:ℤ) else -1) ^ vp 13 L := by
  simp only [hilbertFormula,show (13:ℕ) ≠ 2 by decide,if_false,hk,pow_zero,mul_zero,
    zero_mul,Nat.cast_zero,mul_one]
  change 1 * _ = _
  rw [one_mul]
  norm_num

theorem local_sign_B_thirteen {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classB (t^2) z) (tn : t ≠ 0)
    (prim : (t:ZMod 13) ≠ 0 ∨ PrimitiveAt 13 z) :
    localProduct true 13 t z = -1 := by
  let L := tangent true t z
  have hn := tangent_nonzero (r:=true) tn h
  have Q0 : -55905842187041*t^2+44516641*z 1^2+(-4453)*z 2^2=0 := by
    have hh := h.1
    change (2175183219209-58081025406250)*t^2+44516641*z 1^2-4453*z 2^2=0 at hh
    linear_combination hh
  have Q1 : 58081025406250*t^2+4453*z 2^2+(-9997)*z 0^2=0 := by
    have hh := h.2.1
    change (58081025406250-0)*t^2+4453*z 2^2-9997*z 0^2=0 at hh
    linear_combination hh
  have ht : (t:ZMod 13) ≠ 0 := by
    intro ht
    have e01 := ramified_conic (A:=-55905842187041) (B:=3424357) (C:=-4453) (u:=z 1) (v:=z 2) (by decide)
      (by decide) (by linear_combination Q0) ht
    have e02 := ramified_conic (A:=58081025406250) (B:=-769) (C:=4453) (u:=z 0) (v:=z 2) (by decide)
      (by decide) (by linear_combination Q1) ht
    obtain ⟨i,hi⟩ := prim.resolve_left (by simpa using ht)
    fin_cases i
    · exact hi e02.1
    · exact hi e01.1
    · exact hi e01.2
  have reflect {a b c u v w x y : ℤ} (ha : (a:ZMod 13) ≠ 0) (hu : (u:ZMod 13) ≠ 0)
      (bc : -b*c ≠ 0) (vbc : vp 13 (-b*c) % 2 = 1)
      (P : a*u^2+b*v^2+c*w^2=0) (Q : a*t^2+b*x^2+c*y^2=0) (nz : a*u*t+b*v*x+c*w*y≠0) :
      vp 13 (a*u*t+b*v*x+c*w*y) % 2 = if ((a*u*t+b*v*x+c*w*y:ℤ):ZMod 13)=0 then 1 else 0 := by
    have hh := tangent_parity_at_coordinate (p:=13) (show (↑(2:ℤ):ZMod 13) ≠ 0 by decide) ha bc P Q
      (by change ((u*t:ℤ):ZMod 13) ≠ 0; push_cast; exact mul_ne_zero hu ht) nz
    rwa [vbc] at hh
  have v0 : vp 13 (L 0) % 2 = if (L 0:ZMod 13)=0 then 1 else 0 :=
    reflect (u:=6) (v:=-12769) (w:=-1085365) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) Q0 (hn 0)
  have v1 : vp 13 (L 1) % 2 = if (L 1:ZMod 13)=0 then 1 else 0 :=
    reflect (u:=-6) (v:=614125) (w:=614125) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) Q1 (hn 1)
  have xor : ((L 0:ZMod 13)=0 ∧ (L 1:ZMod 13)≠0) ∨ ((L 0:ZMod 13)≠0 ∧ (L 1:ZMod 13)=0) := by
    let T0 (t v w : ZMod 13) := (-55905842187041)*6*t+44516641*(-12769)*v+(-4453)*(-1085365)*w
    let T1 (t w u : ZMod 13) := 58081025406250*(-6)*t+4453*614125*w+(-9997)*614125*u
    have test : ∀ t u v w : ZMod 13, t ≠ 0 → -55905842187041*t^2+44516641*v^2+(-4453)*w^2=0 →
        (T0 t v w = 0 ∧ T1 t w u ≠ 0) ∨ (T0 t v w ≠ 0 ∧ T1 t w u = 0) := by
      unfold T0 T1
      decide +kernel
    have eq0 : (L 0:ZMod 13) = T0 t (z 1) (z 2) := by
      change (((-55905842187041)*6*t+44516641*(-12769)*z 1+(-4453)*(-1085365)*z 2:ℤ):ZMod 13) = _
      simp [T0]
      ring
    have eq1 : (L 1:ZMod 13) = T1 t (z 2) (z 0) := by
      change ((58081025406250*(-6)*t+4453*614125*z 2+(-9997)*614125*z 0:ℤ):ZMod 13) = _
      simp [T1]
      ring
    rw [eq0,eq1]
    exact test _ _ _ _ ht (by simpa using congrArg (fun n : ℤ => (n:ZMod 13)) Q0)
  have par : (vp 13 (L 0)+vp 13 (L 1)) % 2 = 1 := by
    rcases xor with hz|hz <;> simp [hz.1,hz.2] at v0 v1 <;> omega
  have kth (j : Fin 3) : vp 13 (classA j) = 0 := by fin_cases j <;> decide +kernel
  change (∏ j : Fin 3, hilbertFormula 13 (L j) (classA j)) = -1
  rw [Fin.prod_univ_three]
  simp only [unit_symbol_thirteen _ _ (kth _)]
  have residues : ∀ j : Fin 3, (if (unitPart 13 (classA j) % 13)^6 % 13 = 1 then (1:ℤ) else -1) =
      (![-1,-1,1] : Fin 3 → ℤ) j := by decide +kernel
  rw [residues,residues,residues]
  change (-1:ℤ)^vp 13 (L 0) * (-1)^vp 13 (L 1) * 1^vp 13 (L 2) = -1
  rw [one_pow,mul_one,← pow_add]
  exact ((Nat.odd_iff.mpr par).neg_one_pow)

#print axioms local_sign_B_thirteen

end MagicSquareRank5544

