import MagicSquareResearch.Rank5544PlacesSwitch
import MagicSquareResearch.Rank5544BridgeThirteen

/-! Local Hilbert products on the original B cover at 5, 11 and 17. -/
namespace MagicSquareRank5544.ClassB
open MagicSquareCorner5544

def evalAt (p : ℕ) (i : Fin 3) (t u v w : ZMod (placeMod p)) : ℤ :=
  let z : Fin 3 → ZMod (placeMod p) := ![u,v,w]
  localEval p (classA i) (coeff true i) (points true i) ![t,z (i+1),z (i+2)]

set_option maxHeartbeats 1200000 in
theorem evalAt_sound (mul : HilbertMulLeft) (signs : HilbertSigns) {p : ℕ} (hp : p.Prime)
    {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z) (tn : t≠0) (i : Fin 3)
    (read : evalAt p i t (z 0) (z 1) (z 2) ≠ 0) :
    hilbertFormula p (tangent true t z i) (classA i) = evalAt p i t (z 0) (z 1) (z 2) := by
  let Z (j : Fin 3) := (z j : ZMod (placeMod p))
  have ze : ![Z 0,Z 1,Z 2]=Z := by funext j; fin_cases j <;> rfl
  have pe : (fun j => (projection t z i j:ZMod (placeMod p))) =
      (![↑t,Z (i+1),Z (i+2)] : Fin 3 → ZMod (placeMod p)) := by funext j; fin_cases j <;> rfl
  have E : evalAt p i t (z 0) (z 1) (z 2) =
      localEval p (classA i) (coeff true i) (points true i)
        (fun j => (projection t z i j : ZMod (placeMod p))) := by
    change localEval _ _ _ _ ![↑t,(![Z 0,Z 1,Z 2]) (i+1),(![Z 0,Z 1,Z 2]) (i+2)] = _
    rw [pe,ze]
  rw [E] at read ⊢
  have hn : polarAt (coeff true i) (points true i) (projection t z i)≠0 := by
    simpa only [polarAt,Int.cast_id,polar,tangent] using (tangent_nonzero (r:=true) tn h i)
  have ss := localEval_sound mul signs hp (k:=classA i) (c:=coeff true i)
    (u:=points true i) (x:=projection t z i) ((by decide +kernel : ∀ j, classA j≠0) i)
    (by rintro rfl; exact (by decide +kernel : ∀ j, vp 2 (classA j)=0) i)
    ((by decide +kernel : ∀ j, quad (coeff true j) (points true j)=0) i)
    (project_conic (r:=true) h i) hn read
  simpa only [polarAt,Int.cast_id,polar,tangent] using ss

theorem eq_one {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z) :
    9997*(z 0)^2=44516641*(z 1)^2+2175183219209*t^2 := by
  have e := h.2.2
  change (0-2175183219209)*t^2+9997*(z 0)^2-44516641*(z 1)^2=0 at e
  linarith only [e]

theorem eq_two {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z) :
    9997*(z 0)^2=4453*(z 2)^2+58081025406250*t^2 := by
  have e := h.2.1
  change (58081025406250-0)*t^2+4453*(z 2)^2-9997*(z 0)^2=0 at e
  linarith only [e]

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem eleven_unit {t : ℤ} {z : Fin 3 → ℤ} (h : coverEquations classB (t^2) z)
    (cp : IsCoprime (z 0) t) : (z 0:ZMod 11)≠0 := by
  intro hu
  have ht := (primitive_pair (by decide : Nat.Prime 11) cp).resolve_right (by simpa using hu)
  have he := eq_one h
  have re := congrArg (fun n : ℤ => (n:ZMod 11)) he
  push_cast at re
  rw [hu] at re
  have hv : (z 1:ZMod 11)=0 := by
    simpa [show (44516641:ZMod 11)≠0 by decide,show (2175183219209:ZMod 11)=0 by decide] using re.symm
  obtain ⟨u,eu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu
  obtain ⟨v,ev⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
  rw [eu,ev] at he
  have scaled : 197743929019*t^2=11*(9997*u^2-44516641*v^2) := by
    have e : 11*(197743929019*t^2)=11*(11*(9997*u^2-44516641*v^2)) := by linear_combination -he
    exact mul_left_cancel₀ (by decide : (11:ℤ)≠0) e
  have red := congrArg (fun n : ℤ => (n:ZMod 11)) scaled
  push_cast at red
  have hn : (197743929019:ZMod 11)≠0 := by decide
  exact ht (by simpa [show (11:ZMod 11)=0 by decide,hn] using red)

def smallSign (p : ℕ) : ℤ := if p=11 then 1 else -1

/-- Order the quantifiers so the two conic equations prune the residue classes separately. -/
abbrev SmallTestOver (p n : ℕ) (ev : Fin 3 → ZMod n → ZMod n → ZMod n → ZMod n → ℤ) := ∀ t u : ZMod n,
  (t≠0 ∨ u≠0) → (p=11 → u≠0) →
  ∀ v : ZMod n, 9997*u^2=44516641*v^2+2175183219209*t^2 →
  ∀ w : ZMod n, 9997*u^2=4453*w^2+58081025406250*t^2 →
  ev 0 t u v w * ev 1 t u v w * ev 2 t u v w = smallSign p

abbrev SmallTest (p : ℕ) := SmallTestOver p (placeMod p) (evalAt p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem small_tests : SmallTest 5 ∧ SmallTest 11 ∧ SmallTest 17 := by
  exact ⟨(by decide +kernel : SmallTestOver 5 5 (evalAt 5)),
    (by decide +kernel : SmallTestOver 11 11 (evalAt 11)),
    (by decide +kernel : SmallTestOver 17 17 (evalAt 17))⟩

theorem small_places (mul : HilbertMulLeft) (signs : HilbertSigns) {p : ℕ}
    (mem : p=5 ∨ p=11 ∨ p=17) {t : ℤ} {z : Fin 3 → ℤ}
    (h : coverEquations classB (t^2) z) (tn : t≠0) (cp : IsCoprime (z 0) t) :
    localProduct true p t z = smallSign p := by
  have hp : p.Prime := by rcases mem with rfl|rfl|rfl <;> decide
  have hm : placeMod p = p := by rcases mem with rfl|rfl|rfl <;> decide
  have test : SmallTest p := by
    rcases mem with rfl|rfl|rfl
    · exact small_tests.1
    · exact small_tests.2.1
    · exact small_tests.2.2
  have eq := test t (z 0) (by rw [hm]; exact primitive_pair hp cp)
    (by rintro rfl; exact eleven_unit h cp) (z 1)
    (by simpa using congrArg (fun n : ℤ => (n:ZMod (placeMod p))) (eq_one h)) (z 2)
    (by simpa using congrArg (fun n : ℤ => (n:ZMod (placeMod p))) (eq_two h))
  have sn : smallSign p≠0 := by unfold smallSign; split <;> decide
  have nn := mul_ne_zero_iff.mp (eq ▸ sn : evalAt p 0 t (z 0) (z 1) (z 2) *
    evalAt p 1 t (z 0) (z 1) (z 2) * evalAt p 2 t (z 0) (z 1) (z 2) ≠ 0)
  change (∏ i : Fin 3, hilbertFormula p (tangent true t z i) (classA i)) = _
  rw [Fin.prod_univ_three,evalAt_sound mul signs hp h tn 0 (mul_ne_zero_iff.mp nn.1).1,
    evalAt_sound mul signs hp h tn 1 (mul_ne_zero_iff.mp nn.1).2,
    evalAt_sound mul signs hp h tn 2 nn.2,eq]

#print axioms small_places
end MagicSquareRank5544.ClassB
